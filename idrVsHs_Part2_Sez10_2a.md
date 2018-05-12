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

%default total 

public export
data SnocList : List a -> Type where
     Empty : SnocList []
     Snoc : (rec : SnocList xs) -> SnocList (xs ++ [x])

export
snocList : (xs : List a) -> SnocList xs

snocListHelp : (snoc : SnocList input) -> (rest : List a) ->
               SnocList (input ++ rest)
snocListHelp {input} snoc [] = rewrite appendNilRightNeutral input in snoc
snocListHelp {input} snoc (x :: xs) = rewrite appendAssociative input [x] xs in
                     snocListHelp (Snoc snoc {x}) xs

snocList xs = snocListHelp Empty xs

||| reverse based on SnocList view, implementation that avoids using Helper function
export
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
   TypeOperators
   , GADTs
   , TypeFamilies
   , DataKinds
   , PolyKinds
   , ScopedTypeVariables 
   -- , KindSignatures
   -- , FlexibleContexts
   -- , FlexibleInstances
   -- , TypeInType
#-}
{-# OPTIONS_GHC -fwarn-incomplete-patterns #-}

module Part2.Sez10_2a where
import Data.Type.Equality
import Data.SingBased.Nat (Nat(..), type SNat, type Sing(..), integerToNat, natToInteger)
import Data.SingBased.List (List(..), type Sing(..))
import qualified Data.SingBased.List as L
import Data.Singletons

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
However `snocListHelp` `input` argument is no longer implicit `{input}` and results in 
one `sAppend` call at each recursive step.
This becomes quadratic complexity, ouch!  The only reason why we cary `input` around is to use it as an argument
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

Linear solution attempt using ISing
----------------------------------
The idea is to move the cost of carrying around `input` to type class constraints 

```Haskell
snocListHelp' :: forall (input :: List a) (rest :: List a) . 
                 SingI input =>  SnocList input -> Sing rest -> SnocList (L.Append input rest)
snocListHelp' snoc SLNil = case sym (appendNilRightNeutral (sing :: Sing input)) of Refl -> snoc
snocListHelp' snoc (SLCons x xs) 
      = case sym (appendAssociative (sing :: Sing input) (L.sOneElem x) xs) of
           Refl ->  undefined -- snocListHelp' (Snoc snoc x) xs 
```

To compile commented out code I need to tell GHC that `L.Append list ('LCons x 'LNil)` has SingI instance.  
I can, and have, derived this:

```
instance forall a (n1 :: a) (n2 :: List a). (SingI n1, SingI n2) => SingI ('LCons n1 n2) where
   sing = undefined
```
but GHC 8.2.2 does not allow me to express this (assuming some additional pragmas):
```
instance forall a (x :: a) (list :: List a). (SingI list, SingI x) => SingI (L.Append list ('LCons x 'LNil)) where 
   sing = undefined
```
ghc error:
```
   • Illegal type synonym family application in instance:
        L.Append list ('LCons x 'LNil)
   • In the instance declaration for
        ‘SingI (L.Append list ( 'LCons x  'LNil))’
```

Reversing Vect 
--------------
I have implemented two versions of `myReverse` for `Vect`.
 
* [Part2.Sez10_2aVect.hs](../blob/master/src/Part2/Sez10_2aVect.hs)
* [Part2.Sez10_2aVect2.hs](../blob/master/src/Part2/Sez10_2aVect2.hs)

[Part2.Sez10_2aVect.hs](../blob/master/src/Part2/Sez10_2aVect.hs) approach mimics closely the list version above.   
The take away is:

* I had to use `:~~:` instead of `:~:` because ghc considered `appendNilRightNeutral`, `appendAssociative`
  equalities having different RHS and LHS kinds
* I had big hope that I will be able to replace `Sing list` evidence in `appendNilRightNeutral`, `appendAssociative` 
  with SNat` but I have failed. If that works my hope is to recover linear cost.

[Part2.Sez10_2aVect2.hs](../blob/master/src/Part2/Sez10_2aVect2.hs) is simpler and has linear cost!
This is basically the same code as a straightforward implementation of `reverse` for `Vect` that uses 
accumulator, see 
[my presentation 1](https://github.com/rpeszek/presentations-code/blob/master/precise-types/src/Present/P5_VectRev1.hs)
and 
[my presentation 2](https://github.com/rpeszek/presentations-code/blob/master/precise-types/src/Present/P6_VectRev2.hs).

Compared to [Part2.Sez10_2aVect.hs](../blob/master/src/Part2/Sez10_2aVect.hs),
[Part2.Sez10_2aVect2.hs](../blob/master/src/Part2/Sez10_2aVect2.hs) is less a "type level" code.
It does not use `SVect` or `VAppend` type family.  The only proofs needed are about `Nat` and `+` and those do
not add to the computational cost (the need for `Sing list` evidence has been averted).
