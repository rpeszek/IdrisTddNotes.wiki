>Markdown generated from:  
>_Source idr program:_  [/src/Part2/Sec5_3_3.idr](../blob/master/src/Part2/Sec5_3_3.lhs)  
>_Source lhs program:_ [/src/Part2/Sec5_3_3.lhs](../blob/master/src/Part2/Sec5_3_3.lhs)

Section 5.3.3. Dependent Pair vs Haskell
========================================

Idris code example
------------------  
```Idris
module Part2.Sec5_3_3
import Data.Vect

{-
Note, Idris figures out Vect size.  
In Haskell "_" == "I do not care"  
In Idris "_" == " You figure it out"
-}
||| Conversion between a list and dependent pair
||| Think about using strong dependent types in runtime calcuations.
listToVect : List a -> (n ** Vect n a)
listToVect [] = (_ ** [])
listToVect (x :: xs) = 
        let (_ ** vxs) = listToVect xs
        in (_ ** x :: vxs)
```


Compared to Haskell
-------------------
Note, standard approach in Haskell is to use existential type (or GADT which gives
equivalent functionality).  Typical name used in Haskell for this starts with 'Some'
 
This follows the idea from 5.3.2 and naming convention from the book so instead of
`SomeVect` I have `VectUnknown`

```Haskell
 {-# LANGUAGE DeriveFunctor
    , StandaloneDeriving
    , GADTs
    , KindSignatures
    , DataKinds
    , TypeOperators 
    , ScopedTypeVariables
    , RankNTypes
 #-}
 {-# OPTIONS_GHC -fwarn-incomplete-patterns #-}

 module Part2.Sec5_3_3 where
 import GHC.TypeLits
 import Part2.Sec3_2_3 (Vect(..))
 import Data.Proxy

 {-| 
  Provides link between Nat types and values. Often called Natty.
  SNat allows to lift from value n to type n. And provides run time reflexion.
  Note: using predecessor (n - 1) instead of (1 + n) seems, in some cases, 
  to work better see Part2.Sec6_2_1 
 -}
 data SNat (n :: Nat) where
  SZ :: SNat 0
  SS :: SNat n -> SNat (1 + n)

 deriving instance Show (SNat n) 

 {-| In Haskell, this would be typically called SomeVect -}
 data VectUnknown a where 
    MkVect :: SNat n -> Vect n a -> VectUnknown a 
  
 deriving instance Show a => Show (VectUnknown a) 

 listToVect :: [a] -> VectUnknown a
 listToVect [] = MkVect SZ Nil
 listToVect (x : xs) = 
              let forXs = listToVect xs
              in case forXs of
              MkVect nx forXsV -> MkVect (SS nx) (x ::: forXsV) 
```

ghci:
```
*Part2.Sec5_3_3> listToVect [1,2,3]
MkVect (SS (SS (SS SZ))) (1 ::: (2 ::: (3 ::: Nil)))
*Part2.Sec5_3_3> 
```
There is also a CPS approach (singletons) (uses RankNTypes).  
GHC.TypeLits are not the easiest to use here.  See `withNat`, `withSomeNat`,
`withSomeVect` in 
[/src/Util/NonLitsNatAndVector.hs](../blob/master/src/Util/NonLitsNatAndVector.hs)  
But approaches should be equivalent

```Haskell
 withVectUnknown :: VectUnknown a -> (forall n . SNat n -> Vect n a -> r) -> r
 withVectUnknown (MkVect n v) f = f n v

 withListAsVect :: [a] -> (forall n . SNat n -> Vect n a -> r) -> r 
 withListAsVect list f = withVectUnknown (listToVect list) f

 test = withListAsVect [1,2,3] $ \n vect -> show vect
```

ghci:
```
*Part2.Sec5_3_3> test
"1 ::: (2 ::: (3 ::: Nil))"
```
