------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of IO
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --guardedness #-}

module IO.Effectful where

open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Monad using (RawMonad)

open import IO.Base

------------------------------------------------------------------------
-- Structure

functor : RawFunctor IO
functor = record { _<$>_ = fmap }

applicative : RawApplicative IO
applicative = record
  { rawFunctor = functor
  ; pure = pure
  ; _<*>_ = ap
  }

monad : RawMonad IO
monad = record
  { rawApplicative = applicative
  ; _>>=_ = _>>=ˢ_
  }
