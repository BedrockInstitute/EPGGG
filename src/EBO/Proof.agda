{-# OPTIONS --safe --without-K #-}
-- The three fields of the comparison theorem, proved independently.
module EBO.Proof where

open import EBO.Statement using (BrouwerTree; Bounds; BoundsFor; realiseNotation)
import EBO.WellFoundedness as WellFoundedness
import EBO.LowerBound as LowerBound
import EBO.UpperBound as UpperBound

theorem : Bounds
BoundsFor.witness theorem = WellFoundedness.witness
BoundsFor.lower   theorem = LowerBound.lower
BoundsFor.upper   theorem = UpperBound.upper

EBO : BrouwerTree
EBO = realiseNotation (BoundsFor.witness theorem)
