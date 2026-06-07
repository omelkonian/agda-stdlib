------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of Covec
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --sized-types #-}

module Codata.Sized.Covec.Effectful where

open import Codata.Sized.Conat using (Conat; zero; suc)
open import Codata.Sized.Covec using (Covec; _∷_; []; map; replicate; ap)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative)

functor : ∀ {i n} → RawFunctor (λ A → Covec A n i)
functor = record { _<$>_ = map }

applicative : ∀ {i n} → RawApplicative (λ A → Covec A n i)
applicative = record
  { rawFunctor = functor
  ; pure = replicate _
  ; _<*>_  = ap
  }
