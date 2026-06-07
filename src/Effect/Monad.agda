------------------------------------------------------------------------
-- The Agda standard library
--
-- Monads
------------------------------------------------------------------------

-- Note that currently the monad laws are not included here.

{-# OPTIONS --cubical-compatible --safe #-}

module Effect.Monad where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Effect.Choice using (RawChoice)
open import Effect.Core using (Level↑; Set↑; ℓ↑; ℓ↑′)
open import Effect.Empty using (RawEmpty)
open import Effect.Applicative as App
  using (RawApplicative; RawApplicativeZero; mkRawApplicative; RawAlternative)
open import Function.Base using (id; flip; _∘′_)
open import Level using (Level; Setω)

private
  variable
    ℓ ℓ′ ℓᵤ : Level
    A : Set ℓ
    B : Set ℓ′
    C : Set ℓ

------------------------------------------------------------------------
-- The type of raw monads

record RawMonad (F : Set↑ ℓ↑) : Setω where
  infixl 1 _>>=_ _>>_ _>=>_
  infixr 1 _=<<_ _<=<_
  field
    rawApplicative : RawApplicative F
    _>>=_ : F A → (A → F B) → F B

  open RawApplicative rawApplicative public

  _>>_ : F A → F B → F B
  _>>_ = _*>_

  _=<<_ : (A → F B) → F A → F B
  _=<<_ = flip _>>=_

  _>=>_ : (A → F B) → (B → F C) → (A → F C)
  (f >=> g) a = f a >>= g

  _<=<_ : (B → F C) → (A → F B) → (A → F C)
  _<=<_ = flip _>=>_

  when : Bool → F (⊤ {ℓᵤ}) → F (⊤ {ℓᵤ})
  when true m = m
  when false m = pure _

  unless : Bool → F (⊤ {ℓᵤ}) → F (⊤ {ℓᵤ})
  unless = when ∘′ not

-- When the level function is the identity, a join/μ operator is definable

module Join {F : Set↑ id} (M : RawMonad F) where
  open RawMonad M

  join : F (F A) → F A
  join = _>>= id

-- Smart constructor

module _ where

  open RawMonad
  open RawApplicative

  mkRawMonad :
    (F : Set↑ ℓ↑) →
    (pure : ∀ {ℓ} {A : Set ℓ} → A → F A) →
    (bind : ∀ {ℓ ℓ′} {A : Set ℓ} {B : Set ℓ′} → F A → (A → F B) → F B) →
    RawMonad F
  mkRawMonad F pure _>>=_ .rawApplicative =
    mkRawApplicative _ pure (λ mf mx → mf >>= λ f → mx >>= λ x → pure (f x))
  mkRawMonad F pure _>>=_ ._>>=_ = _>>=_

------------------------------------------------------------------------
-- The type of raw monads with a zero

record RawMonadZero (F : Set↑ ℓ↑) : Setω where
  field
    rawMonad : RawMonad F
    rawEmpty : RawEmpty F

  open RawMonad rawMonad public
  open RawEmpty rawEmpty public

  rawApplicativeZero : RawApplicativeZero F
  rawApplicativeZero = record
    { rawApplicative = rawApplicative
    ; rawEmpty = rawEmpty
    }

------------------------------------------------------------------------
-- The type of raw monadplus

record RawMonadPlus (F : Set↑ ℓ↑) : Setω where
  field
    rawMonadZero : RawMonadZero F
    rawChoice    : RawChoice F

  open RawMonadZero rawMonadZero public
  open RawChoice rawChoice public

  rawAlternative : RawAlternative F
  rawAlternative = record
    { rawApplicativeZero = rawApplicativeZero
    ; rawChoice = rawChoice
    }

------------------------------------------------------------------------
-- The type of raw monad transformer

-- F has been RawMonadT'd as TF
record RawMonadTd (F : Set↑ ℓ↑) (TF : Set↑ ℓ↑′) : Setω where
  field
    lift : F A → TF A
    rawMonad : RawMonad TF

  open RawMonad rawMonad public

-- F maps the inner monad's Level↑ to the transformed monad's Level↑
-- T maps a Set↑ (using ℓ↑ₘ) to another Set↑ (using F ℓ↑ₘ)
RawMonadT : (F : Level↑ → Level↑) → (∀ {ℓ↑ₘ : Level↑} → Set↑ ℓ↑ₘ → Set↑ (F ℓ↑ₘ)) → Setω
RawMonadT F T = ∀ {ℓ↑ₘ : Level↑} {M : Set↑ ℓ↑ₘ} → RawMonad M → RawMonadTd M (T M)
