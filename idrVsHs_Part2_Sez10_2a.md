>Markdown generated from:  
>_Source idr program:_  [/src/Part2/Sez10_2a.idr](../blob/master/src/Part2/Sez10_2a.idr)  
>_Source lhs program:_ [/src/Part2/Sez10_2a.lhs](../blob/master/src/Part2/Sez10_2a.lhs)

Sections 10.2.1 - 10.2.2 SnocList view and fast reverse
=======================================================

Idris code example
------------------  
```Idris
{- 
 SnocList and liner cost reverse examples from 10.2.1 and 10.2.2 
 "snoc" == reverse "cons"
-}

module Part2.Sez10_2a

data SnocList : List a -> Type where
     Empty : SnocList []
     Snoc : (rec : SnocList xs) -> SnocList (xs ++ [x])

snocList : (xs : List a) -> SnocList xs

snocListHelp : (snoc : SnocList input) -> (rest : List a) ->
               SnocList (input ++ rest)
snocListHelp {input} snoc [] = rewrite appendNilRightNeutral input in snoc
snocListHelp {input} snoc (x :: xs) = rewrite appendAssociative input [x] xs in
                     snocListHelp (Snoc snoc {x}) xs

snocList xs = snocListHelp Empty xs

||| reverse based on SnocList view, implementation that avoids using Helper function
myReverse : List a -> List a
-- with argument is not recreated in recursive step
myReverse input with (snocList input)
  myReverse [] | Empty = []
  myReverse (xs ++ [x]) | (Snoc rec) = x :: myReverse xs | rec -- passed with argument

{-
idris repl:
*Part2/Sec10_2a> myReverse [1..10]
[10, 9, 8, 7, 6, 5, 4, 3, 2, 1] : List Integer
*Part2/Sec10_2a> :t appendNilRightNeutral
appendNilRightNeutral : (l : List a) -> l ++ [] = l
*Part2/Sec10_2a> :t appendAssociative
appendAssociative : (l : List a) ->
                    (c : List a) -> (r : List a) -> l ++ c ++ r = (l ++ c) ++ r
-}
```


Compared to Haskell
-------------------

A straightforward conversion of Idris code has quadratic cost (Idris code has linear cost).

```Haskell
{-# LANGUAGE 
   TemplateHaskell
   , TypeOperators
   , GADTs
   , TypeFamilies
   , DataKinds
   , PolyKinds
   , KindSignatures
   , EmptyCase
   , RankNTypes
   , LambdaCase
   , ScopedTypeVariables 
   , FlexibleContexts
#-}
{-# OPTIONS_GHC -fwarn-incomplete-patterns #-}

module Part2.Sez10_2a where
import Data.Type.Equality
import Util.SingVector (Nat(..), type SNat, type Sing(..), integerToNat, natToInteger, sHalf)
import Util.SingList (List(..), type Sing(..))
import qualified Util.SingList as L
import Data.Singletons
import Part2.Sez10_1 (testWithList)

data SnocList (xs :: List a) where
   Empty :: SnocList 'LNil
   Snoc :: forall (xs :: List a) (x :: a). 
                 SnocList xs -> Sing x -> SnocList (L.Append xs (L.OneElem x))

snocListHelp :: forall (input :: List a) (rest :: List a) . 
                 Sing input ->  SnocList input -> Sing rest -> SnocList (L.Append input rest)
snocListHelp input snoc SLNil = case sym (appendNilRightNeutral input) of Refl -> snoc
snocListHelp input snoc (SLCons x xs) 
      = case sym (appendAssociative input (L.sOneElem x) xs) of
           Refl ->  snocListHelp (L.sAppend input (L.sOneElem x)) (Snoc snoc x) xs 
```

Similarly to Idris ghc needs `appendNilRightNeutral` and `appendAssociative` theorems to compile.
However `snocListHelp` `input` argument is no longer implicit and results in 
one `sAppend` call at each recursive step.
This is quadratic cost, ouch!  The only reason why we cary `input` around is to use it as an argument
to proofs of `appendNilRightNeutral` and `appendAssociative`.
This is a type level aspect that Idris appears to handle without runtime cost!   
TODO - think about it more!

```Haskell
appendNilRightNeutral :: forall (l :: List a) . Sing l -> L.Append l 'LNil :~: l
appendNilRightNeutral SLNil = Refl
appendNilRightNeutral (SLCons x xs) = case appendNilRightNeutral xs of Refl -> Refl

appendAssociative ::  forall (l :: List a) (c :: List a) (r :: List a) .
      Sing l -> Sing c -> Sing r -> L.Append l (L.Append c r) :~: L.Append (L.Append l c) r
appendAssociative SLNil c r = Refl
appendAssociative (SLCons x xs) c r = case appendAssociative xs c r of Refl -> Refl

snocList :: forall (xs :: List a). Sing xs -> SnocList xs
snocList xs = snocListHelp SLNil Empty xs

myReverseHelper :: forall (l :: List a) . SnocList l -> SomeSing (List a)
myReverseHelper Empty = SomeSing SLNil 
myReverseHelper (Snoc sxs x) = case myReverseHelper sxs of
        SomeSing l -> SomeSing $ SLCons x l 

myReverseSing :: forall (l :: List a) . Sing l -> SomeSing (List a)
myReverseSing = myReverseHelper . snocList 

myReverse :: (SingKind a) => List (Demote a) -> List (Demote a)
myReverse list = case withSomeSing list (\xs ->  myReverseSing xs) of 
                   SomeSing res -> fromSing res
```


```
*Part2.Sez10_2a> testWithList [4,2,7,1] integerToNat myReverse natToInteger
[1,7,2,4]
```
