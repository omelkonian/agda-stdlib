------------------------------------------------------------------------
-- The Agda standard library
--
-- Core definitions for universe-polymorphic effects
------------------------------------------------------------------------

-- This module defines Set↑, the type of universe-polymorphic type
-- formers, parametrized by a level function ℓ↑ : Level → Level.
-- A type former F : Set↑ ℓ↑ maps Set ℓ to Set (ℓ↑ ℓ) for all ℓ.

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Core where

open import Level using (Level; Setω)

------------------------------------------------------------------------
-- Level functions

Level↑ : Set
Level↑ = Level → Level

------------------------------------------------------------------------
-- Universe-polymorphic type formers

Set↑ : Level↑ → Setω
Set↑ f = ∀ {ℓ} → Set ℓ → Set (f ℓ)

------------------------------------------------------------------------
-- Variables

variable
  ℓ↑ ℓ↑′ : Level↑
