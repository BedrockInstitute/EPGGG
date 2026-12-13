{-# OPTIONS --safe --without-K #-}
-- The three fields of the comparison theorem, proved independently.
module EBO.Proof where

open import EBO.Statement using (BrouwerTree; Bounds; realiseNotation)
import EBO.WellFoundedness as WellFoundedness
import EBO.LowerBound as LowerBound
import EBO.UpperBound as UpperBound

theorem : Bounds
Bounds.witness theorem = WellFoundedness.witness
Bounds.lower   theorem = LowerBound.lower
Bounds.upper   theorem = UpperBound.upper

EBO : BrouwerTree
EBO = realiseNotation (Bounds.witness theorem)
