------------------------------------------------------------------------
-- The Agda standard library
--
-- Functors
------------------------------------------------------------------------

-- Note that currently the functor laws are not included here.

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Functor where

open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Effect.Core using (Level↑; Set↑; ℓ↑)
open import Function.Base using (const; flip)
open import Level using (Level; Setω)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

private
  variable
    ℓ ℓ′ ℓ″ ℓᵤ : Level
    A : Set ℓ
    B : Set ℓ′
    X : Set ℓ
    Y : Set ℓ′

record RawFunctor (F : Set↑ ℓ↑) : Setω where
  infixl 4 _<$>_ _<$_
  infixl 1 _<&>_
  field
    _<$>_ : (A → B) → F A → F B

  _<$_ : A → F B → F A
  x <$ y = const x <$> y

  _<&>_ : F A → (A → B) → F B
  _<&>_ = flip _<$>_

  ignore : F A → F (⊤ {ℓᵤ})
  ignore fa = const tt <$> fa

-- A functor morphism from F₁ to F₂ is an operation op such that
-- op (F₁ f x) ≡ F₂ f (op x)

record Morphism {ℓ↑₁ ℓ↑₂ : Level↑}
                {F₁ : Set↑ ℓ↑₁}
                {F₂ : Set↑ ℓ↑₂}
                (fun₁ : RawFunctor F₁)
                (fun₂ : RawFunctor F₂) : Setω where
  open RawFunctor
  field
    op     : F₁ X → F₂ X
    op-<$> : (f : X → Y) (x : F₁ X) →
             op (fun₁ ._<$>_ f x) ≡ fun₂ ._<$>_ f (op x)
