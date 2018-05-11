>Markdown generated from:  
>_Source idr program:_  [/src/Part2/Sec6_1_1.idr](../blob/master/src/Part2/Sec6_1_1.idr)  
>_Source lhs program:_ [/src/Part2/Sec6_1_1.lhs](../blob/master/src/Part2/Sec6_1_1.lhs)

Section 6.1.1. Type level functions as type synonyms vs Haskell
===============================================================

Idris code example
------------------  
```Idris
module Part2.Sec6_1_1
import Data.Vect

{-
Fewer concept == smaller conceptual complexity
type aliasing is simply a type level function!!!
-}

||| Type level function with no params
Position : Type
Position = (Double, Double)

testData : List (Double, Double)
testData = [(1,2),(1,3.1)]

testData' : List Position
testData' = [(1,2),(1,3.1)]

||| Naive test function
sumFirst : List Position -> Double
sumFirst list = sum (map fst list)


||| Type level function with one param
Polygon : Nat -> Type
Polygon n = Vect n Position

tri : Polygon 3
tri = [(0.0, 0.0), (3.0, 0.0), (0.0, 4.0)]

||| One param function acting as type synomym
MyList : Type -> Type
MyList = List

testMyList : MyList Integer -> MyList Integer
testMyList = map (+1) 
```


idris repl
```
*src/Part2/Sec6_1_1> sumFirst testData
2.0 : Double
*src/Part2/Sec6_1_1> sumFirst testData'
2.0 : Double

*src/Part2/Sec6_1_1> tri
[(0.0, 0.0), (3.0, 0.0), (0.0, 4.0)] : Vect 3
                                            (Double, Double)
*src/Part2/Sec6_1_1> :t tri
tri : Polygon 3
```
Compared to Haskell
-------------------
Idris simplifies things by removing concept of `type` synonyms.
Haskell can use type families instead of type synonyms as well.
Idris seems much simpler.
 
```Haskell
{-# LANGUAGE  
   TypeFamilies
 , DataKinds
#-}
module Part2.Sec6_1_1 where
import Part2.Sec3_2_3 (Vect(..))
import Part2.Sec5_3_3 (VectUnknown, SNat, listToVect)
import Data.Kind (Type)
import GHC.TypeLits

{- Using type synomyms -}
type Position = (Double, Double)
type Polygon n = Vect n Position

{-| Naive test function -}
sumFirst :: [Position] -> Double
sumFirst list = sum (map fst list)

tri :: Polygon 3
tri = (0.0, 0.0) ::: ((3.0, 0.0) ::: ((0.0, 4.0) ::: VNil))

type PolygonUnk = VectUnknown Position

triUnk :: PolygonUnk
triUnk = listToVect [(0.0, 0.0), (3.0, 0.0), (0.0, 4.0)]

{- Using Type families -}
type family Position' :: Type where
   Position' = (Double, Double) 

type family Polygon' (n :: Nat) :: Type where
    Polygon' n = Vect n (Double, Double) 

{-| Naive test function using list of Type families!-}
sumFirst' :: [Position'] -> Double
sumFirst' list = sum (map fst list)

tri' :: Polygon' 3
tri' = (0.0, 0.0) ::: ((3.0, 0.0) ::: ((0.0, 4.0) ::: VNil))
```

Idris shines!
