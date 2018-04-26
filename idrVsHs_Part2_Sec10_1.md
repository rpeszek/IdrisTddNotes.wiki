>Markdown generated from:  
>_Source idr program:_  [/src/Part2/Sec10_1.idr](../blob/master/src/Part2/Sec10_1.lhs)  
>_Source lhs program:_ [/src/Part2/Sec10_1.lhs](../blob/master/src/Part2/Sec10_1.lhs)

Section 10.1 Idris `ListLast` and `SplitList` views vs Haskell
==============================================================

Idris code example
------------------  
```Idris

module Part2.Sec10_1 

%default total 

{- ListLast view examples -}
data ListLast : List a -> Type where 
   Empty : ListLast [] 
   NonEmpty : (xs : List a) -> (x : a) -> ListLast (xs ++ [x])

total
listLast : (xs : List a) -> ListLast xs
listLast [] = Empty
listLast (x :: xs) = case listLast xs of
      Empty => NonEmpty [] x
      NonEmpty ys y => NonEmpty (x :: ys) y


describeHelper : (input : List Int) -> ListLast input -> String
describeHelper [] Empty = "Empty"
describeHelper (xs ++ [x]) (NonEmpty xs x)
        = "Non-empty, initial portion = " ++ show xs

describeListEnd : List Int -> String
describeListEnd xs = describeHelper xs (listLast xs)

{- cool with syntax adds additional arguments to function implementation -}
describeListEnd' : List Int -> String
describeListEnd' input with (listLast input)
  describeListEnd' [] | Empty = "Empty"
  describeListEnd' (xs ++ [x]) | (NonEmpty xs x)
          = "Non-empty, initial portion = " ++ show xs

|||slow reverse
covering
myReverse : List a -> List a
myReverse input with (listLast input)
    myReverse [] | Empty = []
    myReverse (xs ++ [x]) | (NonEmpty xs x) = x :: myReverse xs


{- SplitList, merge sort example -}
data SplitList : List a -> Type where
     SplitNil : SplitList []
     SplitOne : SplitList [x]
     SplitPair : (lefts : List a) -> (rights : List a) ->
                 SplitList (lefts ++ rights)

total
splitList : (input : List a) -> SplitList input
splitList input = splitListHelp input input
where
  {- the first list acts as a counter only, 
     each step removes 2 elements from the counter and adds new elements to the left 
     when counter is excausted all elements are added to the right -}
  splitListHelp : List a -> (input : List a) -> SplitList input
  splitListHelp _ [] = SplitNil
  splitListHelp _ [x] = SplitOne
  splitListHelp (_ :: _ :: counter) (item :: items)
       = case splitListHelp counter items of
              SplitNil => SplitOne  --cool how Idris figures this out!
              SplitOne {x} => SplitPair [item] [x]
              SplitPair lefts rights => SplitPair (item :: lefts) rights
  splitListHelp _ items = SplitPair [] items

covering
mergeSort : Ord a => List a -> List a
mergeSort input with (splitList input)
   mergeSort [] | SplitNil = []
   mergeSort [x] | SplitOne = [x]
   mergeSort (lefts ++ rights) | (SplitPair lefts rights)
                 -- merge : Ord a => List a -> List a -> List a
                 = merge (mergeSort lefts) (mergeSort rights)


-- TODO 
-- excercises
```


Compared to Haskell
-------------------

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

 module Part2.Sec10_1 where
 import Util.SingVector (Nat(..), type SNat, type Sing(..), integerToNat, natToInteger)
 import Util.SingList (List(..), type Sing(..))
 import qualified Util.SingList as L
 import Part2.Sec9_1
 import Part2.Sec9_2
 import Data.Singletons
 import Data.Singletons.TH
```

`describeList` example
----------------------

```Haskell
 data ListLast  (xs :: List a) where 
    Empty :: ListLast 'LNil 
    NonEmpty :: forall (xs :: List a) (x :: a). Sing xs -> Sing x -> ListLast (L.Append xs (L.OneElem x))
 
 listLast :: forall (xs :: List a) . Sing xs -> ListLast xs
 listLast SLNil = Empty
 listLast (x `SLCons` xs) = case listLast xs of
       Empty -> NonEmpty SLNil x
       NonEmpty ys y -> NonEmpty (SLCons x ys) y

 describeHelper1 :: forall (input :: List a) . (SingKind a, Show (Demote a)) => Sing input -> ListLast input -> String
 describeHelper1 SLNil Empty = "Empty"
 describeHelper1 _ (NonEmpty xs x) = "Non-empty, initial portion = " ++ (show $ fromSing xs)
 
 describeHelper2 :: forall (xs :: List a) . (SingKind a, Show (Demote a)) => Sing xs -> String
 describeHelper2 xs = describeHelper1 xs (listLast xs)
 
 describeListEnd :: (SingKind a, Show (Demote a)) => List (Demote a) -> String
 describeListEnd list = withSomeSing list describeHelper2
```

Int does not have the boilerplate needed by `singletons`, I use `Nat` to test it

```Haskell
 test :: List Nat
 test =  Z `LCons` (S Z) `LCons` LNil
 
 describeListNat :: List Nat -> String
 describeListNat = describeListEnd
```

ghci
```
*Part2.Sec10_1> describeListEnd test
"Non-empty, initial portion = LCons Z LNil"
```

Slow `reverse` example
----------------------

```Haskell
 myReverseHelper :: forall (xs :: List a) . ListLast xs -> Sing xs -> SomeSing (List a)
 myReverseHelper Empty _ = SomeSing SLNil 
 myReverseHelper (NonEmpty xs x) _ = SomeSing $ SLCons x xs 
 
 myReverse :: (SingKind a) => List (Demote a) -> List (Demote a)
 myReverse list = case withSomeSing list (\xs ->  myReverseHelper (listLast xs) xs) of 
                    SomeSing res -> fromSing res
```

ghci
```
*Part2.Sec10_1> myReverse test
LCons (S Z) (LCons Z LNil)
```

Initially, I tried to implement myReverse using 
```
appendTh :: Sing xs -> Sing x -> ('LCons x xs :~: Append xs (OneElem x))
myReverseHelper :: forall (xs :: List a) . Sing xs -> ListLast xs -> Sing xs
```
but it did not seemed right and was it was hard/impossible go far with it. 
`SomeSing (List a)` made things workable.

`mergeSort` example
-------------------

```Haskell
 data SplitList (xs :: List a) where
     SplitNil :: SplitList 'LNil
     SplitOne :: Sing x -> SplitList (L.OneElem x)
     SplitPair :: forall (lefts :: List a) (rights :: List a). 
                 Sing lefts -> Sing rights ->
                 SplitList (L.Append lefts rights)

 -- used for testing only:
 testSplitList :: forall (xs :: List a). SingKind a => SplitList xs -> [List (Demote a)]
 testSplitList SplitNil = [LNil]
 testSplitList (SplitOne x) = [L.oneElem (fromSing x)]
 testSplitList (SplitPair xs ys) = [fromSing xs, fromSing ys]

 splitList :: forall (input :: List a). SingKind a => Sing input -> SplitList input
 splitList input = splitListHelp (fromSing input) input

 splitListHelp :: forall (input :: List a). SingKind a => List (Demote a) -> Sing input -> SplitList input
 splitListHelp _ SLNil = SplitNil
 splitListHelp _ (SLCons x SLNil) = SplitOne x
 splitListHelp (_ `LCons` _ `LCons` counter) (item `SLCons` items) 
       = case splitListHelp counter items of
             SplitNil -> SplitOne item
             SplitOne x ->  SplitPair (L.sOneElem item) (L.sOneElem x)
             SplitPair lefts rights ->  SplitPair (item `SLCons` lefts) rights
 splitListHelp _ items = SplitPair SLNil items
```

ghci:
```
*Part2.Sec10_1> testSplitList $ splitList $ s0 `SLCons` s0 `SLCons` s1 `SLCons` s1 `SLCons` SLNil
[LCons Z (LCons Z LNil),LCons (S Z) (LCons (S Z) LNil)]
```

Unfortunately the standard `merge` function (see `Util.SingList`) does not lift easily with singletons. 
SomeSing needs to be used in the result type to make it work

```Haskell
 sMerge :: forall (xs :: List a) (ys :: List a). (SingKind a, Ord (Demote a)) => Sing xs -> Sing ys -> SomeSing (List a)
 sMerge list1 list2 
       = let xres = L.merge (fromSing list1) (fromSing list2)
         in toSing xres
```

 
```Haskell
 mergeSort :: (SingKind a, Ord (Demote a)) => List (Demote a) -> List (Demote a)
 mergeSort list = case withSomeSing list (\xs -> mergeSortHelper (splitList xs) xs) of
           SomeSing res -> fromSing res

 mergeSortHelper :: forall (xs :: List a). (SingKind a, Ord (Demote a)) => SplitList xs -> Sing xs -> SomeSing (List a)
 mergeSortHelper SplitNil SLNil = SomeSing SLNil
 mergeSortHelper (SplitOne x) _ = SomeSing (L.sOneElem x)
 mergeSortHelper (SplitPair lefts rights) _ 
     = case mergeSortHelper (splitList lefts) lefts of 
         SomeSing leftsRes -> case mergeSortHelper (splitList rights) rights of
           SomeSing rightsRes -> sMerge leftsRes rightsRes 

 testSort = map natToInteger $ L.listToL $ mergeSort $ L.lToList (map integerToNat [4,2,5,1]) 
```

ghci
```
*Part2.Sec10_1> testSort
[1,2,4,5]
```

Exercises
---------

TODO
