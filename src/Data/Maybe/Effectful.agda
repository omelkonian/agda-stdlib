------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of Maybe
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Data.Maybe.Effectful where

open import Data.Maybe.Base using (Maybe; just; nothing; map; _>>=_; _<∣>_; maybe)
open import Effect.Applicative using (RawApplicative; RawApplicativeZero; RawAlternative)
open import Effect.Choice using (RawChoice)
open import Effect.Core using (Set↑)
open import Effect.Empty using (RawEmpty)
open import Effect.Functor using (RawFunctor)
open import Effect.Monad
open import Function.Base using (flip; const; _∘_)
open import Level using (Level)

private
  variable
    a b : Level
    A : Set a
    B : Set b

------------------------------------------------------------------------
-- Maybe applicative functor

functor : RawFunctor Maybe
functor = record
  { _<$>_ = map
  }

applicative : RawApplicative Maybe
applicative = record
  { rawFunctor = functor
  ; pure       = just
  ; _<*>_      = maybe map (const nothing)
  }

empty : RawEmpty Maybe
empty = record { empty = nothing }

choice : RawChoice Maybe
choice = record { _<|>_ = _<∣>_ }

applicativeZero : RawApplicativeZero Maybe
applicativeZero = record
  { rawApplicative = applicative
  ; rawEmpty       = empty
  }

alternative : RawAlternative Maybe
alternative = record
  { rawApplicativeZero = applicativeZero
  ; rawChoice          = choice
  }

------------------------------------------------------------------------
-- Maybe monad

monad : RawMonad Maybe
monad = record
  { rawApplicative = applicative
  ; _>>=_ = _>>=_
  }

join : Maybe (Maybe A) → Maybe A
join = Join.join monad

monadZero : RawMonadZero Maybe
monadZero = record
  { rawMonad = monad
  ; rawEmpty = empty
  }

monadPlus : RawMonadPlus Maybe
monadPlus = record
  { rawMonadZero = monadZero
  ; rawChoice    = choice
  }

module TraversableA {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {a} {A : Set a} → Maybe (F A) → F (Maybe A)
  sequenceA nothing  = pure nothing
  sequenceA (just x) = just <$> x

  mapA : ∀ {a b} {A : Set a} {B : Set b} → (A → F B) → Maybe A → F (Maybe B)
  mapA f = sequenceA ∘ map f

  forA : ∀ {a b} {A : Set a} {B : Set b} → Maybe A → (A → F B) → F (Maybe B)
  forA = flip mapA

module TraversableM {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  open RawMonad Mon

  open TraversableA rawApplicative public
    renaming
    ( sequenceA to sequenceM
    ; mapA      to mapM
    ; forA      to forM
    )
