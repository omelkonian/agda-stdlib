------------------------------------------------------------------------
-- The Agda standard library
--
-- Type constructors giving rise to a semigroup at every type
-- e.g. (List, _++_)
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Choice where

open import Effect.Core using (Set↑; ℓ↑)
open import Level using (Level; Setω)

private
  variable
    ℓ : Level
    A : Set ℓ

record RawChoice (F : Set↑ ℓ↑) : Setω where
  infixr 3 _<|>_ _∣_
  field
    _<|>_ : F A → F A → F A

  -- backwards compatibility: unicode variants
  _∣_ : F A → F A → F A
  _∣_ = _<|>_
