------------------------------------------------------------------------
-- The Agda standard library
--
-- Basic definition and functions on the state monad transformer
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}


module Effect.Monad.State.Transformer.Base where

open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Functor using (RawFunctor)
open import Function.Base using (_∘′_; const; id)
open import Level using (Level; Setω; suc; zero; _⊔_)

private
  variable
    s a : Level
    ℓ↑ : Level↑
    A : Set a
    S : Set s
    M : Set↑ ℓ↑

------------------------------------------------------------------------
-- State monad operations

record RawMonadState
       (S : Set s)
       (M : Set↑ ℓ↑)
       : Setω where
  field
    gets   : (S → A) → M A
    modify : (S → S) → M (⊤ {zero})

  put = modify ∘′ const
  get = gets id

------------------------------------------------------------------------
-- State monad transformer

record StateT
       (S : Set s)
       (M : Set↑ ℓ↑)
       {a : Level}
       (A : Set a)
       : Set (s ⊔ ℓ↑ (s ⊔ a)) where
  constructor mkStateT
  field runStateT : S → M (S × A)
open StateT public

evalStateT : RawFunctor M → StateT S M A → S → M A
evalStateT FM ma s = let open RawFunctor FM in proj₂ <$> runStateT ma s

execStateT : RawFunctor M → StateT S M A → S → M S
execStateT FM ma s = let open RawFunctor FM in proj₁ <$> runStateT ma s
