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
%access public export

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
repl:
*Part2/Sec9_1> removeElem 2 [1,2,3,4,5] (There Here)
[1, 3, 4, 5] : Vect 4 Integer

*Part2/Sec9_1> removeElem_auto 2 [1,2,3,4,5]
[1, 3, 4, 5] : Vect 4 Integer
-}

data Test : (Vect 1 String) -> Type where
   MkTest : Test (removeElem_auto "str" ["hello", "str"]) 

data Test1 : (Vect 1 String) -> Type where
   MkTest1 : Test1 (removeElem "str" ["hello", "str"] (There Here)) 

{-
Note: removeElem is resolved at compile time, same it true for Haskell
repl: 
*Part2/Sec9_1> :t MkTest
MkTest : Test (removeElem_auto "str" ["hello", "str"])

*Part2/Sec9_1> :t MkTest1
MkTest1 : Test1 (removeElem "str" ["hello", "str"] (There Here))
-}

{-
However: this does not compile :) but it does in Haskell :(
data TestWrong : (Vect 1 String) -> Type where
   MkTestWrong : TestWrong (removeElem "str1" ["hello", "str"] (There Here))  

Compiler error:
   |
57 |    MkTestWrong : TestWrong (removeElem "str1" ["hello", "str"] (There Here))  
   |                                                                 ~~~~~~~~~~
When checking type of Part2.Sec9_1.MkTestWrong:
When checking argument later to constructor Data.Vect.There:
        Type mismatch between
                Elem x (x :: xs) (Type of Here)
        and
                Elem "str1" ["str"] (Expected type)
        
        Specifically:
                Type mismatch between
                        "str1"
                and
                        "str"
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
I am using only `Util.SingVector` moving forward. 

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
 import Util.SingVector (Nat(..), Vect(..), SVect(..), type SNat, type Sing(..), SomeKnownSizeVect(..))
 import Util.SingVector (someKnownSizeVectToVect, sVectToVect, s0, s1, s2, s3)
 import qualified Util.SingVector as V2
 import Util.SingVector (type FromTL)
 import GHC.TypeLits hiding (Nat)
 import Data.Kind (Type)
 import Data.Void
 import Data.Type.Equality
 import Data.Singletons
 import Part2.Sec8_3 
```

List `Elem`
----------

```Haskell
 data Elem (ax :: a) (bx :: [a]) where
         Here :: Elem x (x ': xs)
         There :: Elem x xs -> Elem x (y ': xs)
 deriving instance Show (Elem a b)

 oneInList :: Elem 1 (1 ': 2 ':3 ': '[])
 oneInList = Here

 threeInList :: Elem 3 '[1,2,3]
 threeInList = There (There Here)
```

This will not compile (good)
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

Vect `Elem`
----------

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

`Uninhabited`
-------------
`Data.Void` defines function `absurd :: Void -> a` which mimics `void` in Idris.

```Haskell
 void :: Void -> a
 void = absurd 

 class Uninhabited t where
   uninhabited :: t -> Void

 {-| absurd' mimicking Idris -}
 absurd' :: Uninhabited t => t -> Void 
 absurd' = void . uninhabited
```

A type family version of this (which I need later)  
_TODO this needs more thinking_

```Haskell
 type family VoidF :: Void -> a
 type family UninhabitedF :: a -> Void
```


`removeElem` using `singletons`
------------------------------
This is very similar to Idris except the final result is demoted and `fwarn-incomplete-patterns` does not work so well.  
_Note, even using `TypeInType`, I was not able to auto-generate singletons for `Vect n a` itself._   
_I have implemented `SVect` by hand._  

```Haskell
 removeElemDem :: forall (n :: Nat) (val :: a) (xs :: Vect (S n) a) . SingKind a =>
       SNat n -> Sing val ->  SVect xs -> VElem val xs -> Vect n (Demote a)
 removeElemDem _ val (_ `SCons` ys) VHere = sVectToVect ys
 removeElemDem (SS n1) val (y `SCons` ys) (VThere later) = (fromSing y) ::: (removeElemDem n1 val ys later)
 {- While Idris knows that the following case is invalid, 
  GHC picks is up as error: Pattern match(es) are non-exhaustive
  attempt to implement it as `absurd' later` causes compilation errors
 -}
 removeElemDem SZ val (SCons _ SNil) (VThere later) = undefined -- absurd' later

 testRemoveElemDem = removeElemDem s0 s3 (SCons s3 SNil) VHere
```

This version does not `Demote a` and is better and is close to Idris:

```Haskell
 removeElem :: forall (n :: Nat) (val :: a) (xs :: Vect (S n) a) . SingKind a =>
       SNat (S n) -> Sing val ->  SVect xs -> VElem val xs -> SomeKnownSizeVect n a
 removeElem (SS n) val (_ `SCons` ys) VHere = MkSomeKnownSizeVect n ys
 removeElem (SS (SS n)) val (y `SCons` ys) (VThere later) =
       let res = removeElem (SS n) val ys later
       in case res of 
           MkSomeKnownSizeVect _ rys -> MkSomeKnownSizeVect (SS n) $ SCons y rys
 {- The absurd case remains, GHC does not know that we are dealing with one element list,
   for example replacing `SCons _ _` with `SCons _ SNil` would cause Pattern match(es) are non-exhaustive
   error
 -}
 removeElem (SS SZ) val (SCons _ _) (VThere _) = undefined -- absurd' later

 testRemoveElem = removeElem s1 s3 (SCons s3 SNil) VHere
```

ghci:
```
*Part2.Sec9_1> testRemoveElemDem
Nil
*Part2.Sec9_1> someKnownSizeVectToVect testRemoveElem
Nil
```
Nice!


`removeElem` using type families
------------------------------

I had somewhat less luck mimicking Idris's `removeElem` using type families

```Haskell
 type family RemoveElem (val :: a) (xs :: Vect (S n) a) (prf :: VElem val xs) :: Vect n a where
   RemoveElem val (val '::: xs) 'VHere = xs
   RemoveElem val (y '::: ys) ('VThere later) = y '::: RemoveElem val ys later
```

```
*Part2.Sec9_1> :kind! (RemoveElem "str" ("hello" '::: "str" '::: 'Nil) ('VThere 'VHere))
(RemoveElem "str" ("hello" '::: "str" '::: 'Nil) ('VThere 'VHere)) :: Vect
                                                                        ('S 'Z) Symbol
= "hello" '::: 'Nil

*Part2.Sec9_1> :kind! (RemoveElem "str1" ("hello" '::: "str" '::: 'Nil) ('VThere 'VHere))

<interactive>:1:52: error:
    • Expected kind ‘VElem "str1" ("hello" '::: ("str" '::: 'Nil))’,
        but ‘'VThere 'VHere’ has kind ‘VElem
                                         "str1" ("hello" '::: ("str1" '::: 'Nil))’
    • In the third argument of ‘RemoveElem’, namely
        ‘( 'VThere  'VHere)’
      In the type ‘(RemoveElem "str1" ("hello"
                                     ::: ("str" :::  'Nil)) ( 'VThere  'VHere))’
```
Good! 
 
The following code is not very useful (similarly to Idris `RemoveElem` is not resolved)

```Haskell
 data Test (a :: Vect ('S 'Z) Symbol) where
    Test :: Test (RemoveElem "str" ("hello" '::: "str" '::: 'Nil) strInVect) 
```

`Test` compiles (because size is reduced by type family, but there is no evidence of type family actually working.

Unlike Idris, the following also compiles :( 

```Haskell
 data TestWrong (a :: Vect ('S 'Z) Symbol) where
    TestWrong :: TestWrong (RemoveElem "str1" ("hello" '::: "str" '::: 'Nil) strInVect)  
```

TODO I need to study these limitations more.

Interestingly `RemoveElem` also complies when I include the absurd case! 

```Haskell
 type family RemoveElem' (val :: a) (xs :: Vect (S n) a) (prf :: VElem val xs) :: Vect n a where
   RemoveElem' val (val '::: xs) 'VHere = xs
   RemoveElem' val (y '::: 'Nil) ('VThere later) = VoidF (UninhabitedF later)
   RemoveElem' val (y '::: ys) ('VThere later) = y '::: RemoveElem' val ys later

```

I can type the not logical case to invoke the uninhabited case for `RemoveElem'`
and the corresponding case is just not reduced for `RemoveElem`  
ghci:
```
*Part2.Sec9_1> :kind! (RemoveElem' "na" ("str" '::: 'Nil) ('VThere _))
(RemoveElem' "na" ("str" '::: 'Nil) ('VThere _)) :: Vect 'Z Symbol
= VoidF (UninhabitedF _)

*Part2.Sec9_1> :kind! (RemoveElem "na" ("str" '::: 'Nil) ('VThere _))
(RemoveElem "na" ("str" '::: 'Nil) ('VThere _)) :: Vect 'Z Symbol
= RemoveElem "na" ("str" '::: 'Nil) ('VThere _)
```
I cannot evaluate similar nonsense in Idris   
idris repl 
```
*Part2/Sec9_1> removeElem_auto "na" ["str"]
(input):1:1-28:When checking argument prf to function Part2.Sec9_1.removeElem_auto:
        Can't find a value of type 
                Elem "na" ["str"]
```

`isElem` example
----------------

For this example, I am again switching to using `singletons`.  
The `isElem` example uses `EmptyCase` instead of the `impossible` Idris keyword

```Haskell
 notInNil :: VElem ax 'Nil -> Void
 notInNil x = case x of { }

 notInTail ::  (VElem ax xs -> Void) ->
                    ((Sing ax :~: Sing x) -> Void) -> VElem ax (x '::: xs) -> Void
 notInTail notThere notHere VHere = notHere Refl
 notInTail notThere notHere (VThere later) = notThere later
```

The following, unfortunately, does not seem to work (TODO)

```Haskell
 isElem :: DecEq (Sing :: a -> Type) => Sing a -> SVect xs -> Dec (VElem a xs)
 isElem val SNil = No notInNil
 isElem val (SCons x xs) = undefined
```

use of `case decEq val x` or even `case decEq val val` on the RHS of the second case split
```
isElem val (SCons x xs) = case decEq val val of
        Yes Refl -> undefined 
        No notHere -> undefined
```
causes
```
ghc error:
   Could not deduce (DecEq Sing) arising from a use of ‘decEq’
      from the context: DecEq Sing  
```
But narrowing the scope to just `Nat` (from `Sing a` to `SNat n`) makes it work

```Haskell
 isElemNat :: SNat n -> SVect xs -> Dec (VElem n xs)
 isElemNat val SNil = No notInNil
 isElemNat val (SCons x xs) = case decEq val x of
        Yes Refl -> Yes VHere
        No notHere -> case isElemNat val xs of
           Yes prf -> Yes (VThere prf)
           No notThere -> No (notInTail notThere notHere)
```

ghci:
```
*Part2.Sec9_1> isElemNat s1 (SCons s1 SNil)
Yes
```
and the code is the same as in Idris.

I can also fix this using `DecEqSing`, which is probably closer to how I should code dependent types in Haskell 

```Haskell
 isElemSing :: DecEqSing k => forall n (a :: k) (xs :: Vect n k) . Sing a -> SVect xs -> Dec (VElem a xs)
 isElemSing val SNil = No notInNil
 isElemSing val (SCons x xs) = case decEqSing val x of
        Yes Refl -> Yes VHere
        No notHere -> case isElemSing val xs of
           Yes prf -> Yes (VThere prf)
           No notThere -> No (notInTail notThere notHere)
```

ghci:
```
*Part2.Sec9_1> isElemSing s1 (SCons s1 SNil)
Yes
```
