>Markdown generated from:  
>_Source idr program:_  [/src/Part2/Sec9_1.idr](../blob/master/src/Part2/Sec9_1.lhs)  
>_Source lhs program:_ [/src/Part2/Sec9_1.lhs](../blob/master/src/Part2/Sec9_1.lhs)

Section 9.1 Type safe element of Vector vs Haskell
==================================================
This note is about type safe `elem` function and mimicking this in Haskell.

Idris code example
------------------  
```Idris
{-
Code examples about 

data Elem : a -> Vect k a -> Type where
     Here : Elem x (x :: xs)
     There : (later : Elem x xs) -> Elem x (y :: xs)

and

isElem : DecEq a => (value : a) -> (xs : Vect n a) -> Dec (Elem value xs)
-}

module Part2.Sec9_1
import Data.Vect

%default total 

{- This type of code derives automatically with term search !-}
twoTest : Elem 2 [1,2,3]
twoTest = There Here

{- 
second condition derived via interactive development resulted in absurd and I just 
commented it out, the function is still total, uncommented compiles too

Note:
absurd : Uninhabited t => t -> a
later is uninhabited 
-}
removeElem : (value : a) -> (xs : Vect (S n) a) ->
                   (prf : Elem value xs) ->
                   Vect n a
removeElem value (value :: ys) Here = ys
-- removeElem {n = Z} value (y :: []) (There later) = absurd later
removeElem {n = (S k)} value (y :: ys) (There later) = y :: removeElem value ys later

removeElem_auto : (value : a) -> (xs : Vect (S n) a) ->
                  {auto prf : Elem value xs} -> Vect n a
removeElem_auto value xs {prf} = removeElem value xs prf


{-
*Part2/Sec9_1> removeElem 2 [1,2,3,4,5] (There Here)
[1, 3, 4, 5] : Vect 4 Integer

*Part2/Sec9_1> removeElem_auto 2 [1,2,3,4,5]
[1, 3, 4, 5] : Vect 4 Integer
-}


{- 
 Type safe version of elem function 
 elem : Eq ty => (value : ty) -> (xs : Vect n ty) -> Bool
 -}
notInNil : Elem value [] -> Void
notInNil Here impossible
notInNil (There _) impossible

notInTail : (notThere : Elem value xs -> Void) ->
                    (notHere : (value = x) -> Void) -> Elem value (x :: xs) -> Void
notInTail notThere notHere Here = notHere Refl
notInTail notThere notHere (There later) = notThere later

isElem' : DecEq a => (value : a) -> (xs : Vect n a) -> Dec (Elem value xs)
isElem' value [] = No notInNil
isElem' value (x :: xs) = case decEq value x of
          Yes Refl => Yes Here
          No notHere => case isElem' value xs of
                             Yes prf => Yes (There prf)
                             No notThere => No (notInTail notThere notHere)

{-
*Part2/Sec9_1> isElem 1 [2,3,1]
Yes (There (There Here)) : Dec (Elem 1 [2, 3, 1])
-}
```


Compared to Haskell
-------------------

```Haskell
 {-# LANGUAGE 
     TypeOperators
   , GADTs
   , TypeFamilies
   , DataKinds
   , PolyKinds
   , ScopedTypeVariables
   , StandaloneDeriving
   , KindSignatures
   , TypeInType
   , AllowAmbiguousTypes
   , EmptyCase
   , UndecidableInstances 
   , FlexibleContexts
 #-}
 {-# OPTIONS_GHC -fwarn-incomplete-patterns #-}

 module Part2.Sec9_1 where
 import Util.NonLitsNatAndVector
 import qualified Util.SingVector as SingV
 import GHC.TypeLits
 import Data.Kind (Type)
 import Data.Void
 import Data.Type.Equality
 import Data.Singletons
 import Part2.Sec8_3 
 
 data Elem (ax :: a) (bx :: [a]) where
         Here :: Elem x (x ': xs)
         There :: Elem x xs -> Elem x (y ': xs)
 deriving instance Show (Elem a b)

 oneInList :: Elem 1 (1 ': 2 ':3 ': '[])
 oneInList = Here

 threeInList :: Elem 3 '[1,2,3]
 threeInList = There (There Here)
```

This will not compile
```
twoInList :: Elem 2 (1 ': 2 ':3 ': '[])
twoInList = Here
```
ghc error:
```
    • Couldn't match type ‘2’ with ‘1’
      Expected type: Elem 2 '[1, 2, 3]
        Actual type: Elem 2 '[2, 2, 3]

```

The same approach works for Vectors

```Haskell
 data VElem (ax :: a) (vx :: Vect k a) where
         VHere :: VElem x (x '::: xs)
         VThere :: VElem x xs -> VElem x (y '::: xs)
 deriving instance Show (VElem a b)

 twoInVect :: VElem 2 (1 '::: 2 '::: 3 '::: 'Nil)
 twoInVect = VThere VHere

 strInVect :: VElem "str" ("hello" '::: "str" '::: 'Nil)
 strInVect = VThere VHere
```

and I can mimic Idris's removeElem using type families

```Haskell
 type family RemoveElem (val :: a) (xs :: Vect (S n) a) (prf :: VElem val xs) :: Vect n a where
   RemoveElem val (val '::: xs) VHere = xs
   RemoveElem val (y '::: ys) (VThere later) = y '::: RemoveElem val ys later

 data Test (a :: Vect ('S 'Z) Symbol) where
    Test :: Test (RemoveElem "str" ("hello" '::: "str" '::: 'Nil) strInVect)  
```

Use of TypeFamiles has limitations but this example came close!


`isElem` example
----------------

For this example, I am switching to use of `singletons.  
The `isElem` example uses empty match instead of `impossible` keyword

```Haskell
 data SVElem (ax :: a) (vx :: SingV.Vect k a) where
         SVHere :: SVElem x (x 'SingV.::: xs)
         SVThere :: SVElem x xs -> SVElem x (y 'SingV.::: xs)
 deriving instance Show (SVElem a b)

 notInNil :: SVElem ax 'SingV.Nil -> Void
 notInNil x = case x of { }

 notInTail ::  (SVElem ax xs -> Void) ->
                    ((Sing ax :~: Sing x) -> Void) -> SVElem ax (x 'SingV.::: xs) -> Void
 notInTail notThere notHere SVHere = notHere Refl
 notInTail notThere notHere (SVThere later) = notThere later
```

Note, even using `TypeInType`, I was not able to auto-generate singletons for `Vect n a` itself.
But I implemented it by hand.  
The following, unfortunately, does not seem to work (TODO)

```Haskell
 isElem :: DecEq (Sing :: a -> Type) => Sing a -> SingV.SVect xs -> Dec (SVElem a xs)
 isElem val SingV.SNil = No notInNil
 isElem val (SingV.SCons x xs) = undefined
```

use of `case decEq val x` or even `case decEq val val` on the RHS of the second case split
```
isElem val (SingV.SCons x xs) = case decEq val val of
        Yes Refl -> undefined 
        No notHere -> undefined
```
causes
```
ghc error:
   Could not deduce (DecEq Sing) arising from a use of ‘decEq’
      from the context: DecEq Sing  
```
But narrowing the scope to just `Nat` vectors works

```Haskell
 isElemNat :: SingV.SNat n -> SingV.SVect xs -> Dec (SVElem n xs)
 isElemNat val SingV.SNil = No notInNil
 isElemNat val (SingV.SCons x xs) = case decEq val x of
        Yes Refl -> Yes SVHere
        No notHere -> case isElemNat val xs of
           Yes prf -> Yes (SVThere prf)
           No notThere -> No (notInTail notThere notHere)
```

and is the same way as Idris.
