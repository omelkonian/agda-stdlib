------------------------------------------------------------------------
-- The Agda standard library
--
-- Empty values (e.g. [] for List, nothing for Maybe)
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Empty where

open import Effect.Core using (Set↑; ℓ↑)
open import Level using (Level; Setω)

private
  variable
    ℓ : Level
    A : Set ℓ

record RawEmpty (F : Set↑ ℓ↑) : Setω where
  field
    empty : F A

  -- backwards compatibility: unicode variants
  ∅ : F A
  ∅ = empty
