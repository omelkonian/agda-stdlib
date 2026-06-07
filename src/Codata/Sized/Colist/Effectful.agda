------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of Colist
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --sized-types #-}

module Codata.Sized.Colist.Effectful where

open import Codata.Sized.Conat using (infinity)
open import Codata.Sized.Colist using (Colist; _++_; replicate; map; ap; [])
open import Effect.Choice using (RawChoice)
open import Effect.Empty using (RawEmpty)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative; RawApplicativeZero; RawAlternative)

functor : ∀ {i} → RawFunctor (λ A → Colist A i)
functor = record { _<$>_ = map }

applicative : ∀ {i} → RawApplicative (λ A → Colist A i)
applicative = record
  { rawFunctor = functor
  ; pure = replicate infinity
  ; _<*>_  = ap
  }

empty : ∀ {i} → RawEmpty (λ A → Colist A i)
empty = record { empty = [] }

choice : ∀ {i} → RawChoice (λ A → Colist A i)
choice = record { _<|>_ = _++_ }

applicativeZero : ∀ {i} → RawApplicativeZero (λ A → Colist A i)
applicativeZero = record
  { rawApplicative = applicative
  ; rawEmpty = empty
  }

alternative : ∀ {i} → RawAlternative (λ A → Colist A i)
alternative = record
  { rawApplicativeZero = applicativeZero
  ; rawChoice = choice
  }
