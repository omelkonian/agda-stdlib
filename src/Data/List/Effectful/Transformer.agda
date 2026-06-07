------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of List
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Data.List.Effectful.Transformer where

open import Data.List.Base as List using (List; []; _∷_)
import Data.List.Effectful as List
open import Effect.Core using (Level↑; Set↑)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Monad using (RawMonad; RawMonadT; RawMonadTd)
open import Function.Base using (_∘′_; _∘_; _$_)
open import Level using (Level)

private
  variable
    a : Level
    ℓ↑ : Level↑
    M : Set↑ ℓ↑

------------------------------------------------------------------------
-- List monad transformer

record ListT (M : Set↑ ℓ↑) {a : Level} (A : Set a) : Set (ℓ↑ a) where
  constructor mkListT
  field runListT : M (List A)
open ListT public

functor : RawFunctor M → RawFunctor (ListT M)
functor M = record
  { _<$>_ = λ f → mkListT ∘′ (List.map f <$>_) ∘′ runListT
  } where open RawFunctor M

applicative : RawApplicative M → RawApplicative (ListT M)
applicative M = record
  { rawFunctor = functor rawFunctor
  ; pure = mkListT ∘′ pure ∘′ List.[_]
  ; _<*>_  = λ mf ma → mkListT (List.ap <$> runListT mf <*> runListT ma)
  } where open RawApplicative M

monad : RawMonad M → RawMonad (ListT M)
monad M = record
  { rawApplicative = applicative rawApplicative
  ; _>>=_ = λ mas f → mkListT $ do
                       as ← runListT mas
                       List.concat <$> mapM (runListT ∘′ f) as
  } where open RawMonad M; open List.TraversableM M

monadTd : ∀ {ℓ↑ₘ} {M : Set↑ ℓ↑ₘ} → RawMonad M → RawMonadTd M (ListT M)
monadTd M = record
  { lift = mkListT ∘′ (List.[_] <$>_)
  ; rawMonad = monad M
  } where open RawMonad M
