------------------------------------------------------------------------
-- The Agda standard library
--
-- An effectful view of Vec
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Data.Vec.Effectful where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base as Vec hiding (_⊛_)
open import Data.Vec.Properties
open import Effect.Applicative as App using (RawApplicative)
open import Effect.Core using (Set↑)
open import Effect.Functor as Fun using (RawFunctor)
open import Effect.Monad using (RawMonad; module Join; RawMonadT; mkRawMonad)
import Function.Identity.Effectful as Id
open import Function.Base using (flip; _∘_)
open import Level using (Level)

private
  variable
    a : Level
    A : Set a
    n : ℕ

------------------------------------------------------------------------
-- Functor and applicative

functor : RawFunctor (λ A → Vec A n)
functor = record
  { _<$>_ = map
  }

applicative : RawApplicative (λ A → Vec A n)
applicative {n = n} = record
  { rawFunctor = functor
  ; pure = replicate n
  ; _<*>_  = Vec._⊛_
  }

monad : RawMonad (λ A → Vec A n)
monad = record
  { rawApplicative = applicative
  ; _>>=_ = DiagonalBind._>>=_
  }

join : Vec (Vec A n) n → Vec A n
join = Join.join monad

------------------------------------------------------------------------
-- Get access to other monadic functions

module TraversableA {ℓ↑} {F : Set↑ ℓ↑} (App : RawApplicative F) where

  open RawApplicative App

  sequenceA : ∀ {a} {A : Set a} {m} → Vec (F A) m → F (Vec A m)
  sequenceA []       = pure []
  sequenceA (x ∷ xs) = _∷_ <$> x ⊛ sequenceA xs

  mapA : ∀ {a b} {A : Set a} {B : Set b} {m} → (A → F B) → Vec A m → F (Vec B m)
  mapA f = sequenceA ∘ map f

  forA : ∀ {a b} {A : Set a} {B : Set b} {m} → Vec A m → (A → F B) → F (Vec B m)
  forA = flip mapA

module TraversableM {ℓ↑} {M : Set↑ ℓ↑} (Mon : RawMonad M) where

  open RawMonad Mon

  open TraversableA rawApplicative public
    renaming
    ( sequenceA to sequenceM
    ; mapA      to mapM
    ; forA      to forM
    )

------------------------------------------------------------------------
-- Other

-- lookup is a functor morphism from Vec to Identity.

lookup-functor-morphism : (i : Fin n) → Fun.Morphism functor Id.functor
lookup-functor-morphism i = record
  { op     = flip lookup i
  ; op-<$> = lookup-map i
  }

-- lookup is an applicative functor morphism.

lookup-morphism : (i : Fin n) → App.Morphism applicative Id.applicative
lookup-morphism i = record
  { functorMorphism = lookup-functor-morphism i
  ; op-pure = lookup-replicate i
  ; op-<*> = lookup-⊛ i
  }
