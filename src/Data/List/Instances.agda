------------------------------------------------------------------------
-- The Agda standard library
--
-- Typeclass instances for List
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Data.List.Instances where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Effectful
  using (functor; applicative; applicativeZero; alternative; monad
        ; monadZero; monadPlus)
import Data.List.Effectful.Transformer as Trans
  using (functor; applicative; monad)
open import Data.List.Properties
  using (≡-dec)
open import Data.List.Literals
  using (isString)
open import Data.List.Relation.Binary.Pointwise
  using (Pointwise)
open import Data.List.Relation.Binary.Lex.NonStrict
  using (Lex-≤; ≤-isDecTotalOrder)
open import Data.List.Effectful.Transformer using (ListT)
open import Effect.Core using (Level↑; Set↑)
open import Effect.Functor using (RawFunctor)
open import Effect.Applicative using (RawApplicative)
open import Effect.Monad using (RawMonad)
open import Level using (Level)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Binary.PropositionalEquality.Properties
  using (isDecEquivalence)
open import Relation.Binary.TypeClasses
  using (IsDecTotalOrder; IsDecEquivalence; _≟_)

private
  variable
    a ℓ₁ ℓ₂ : Level
    A : Set a
    ℓ↑ : Level↑
    M : Set↑ ℓ↑

instance
  -- List
  listFunctor = functor
  listApplicative = applicative
  listApplicativeZero = applicativeZero
  listAlternative = alternative
  listMonad = monad
  listMonadZero = monadZero
  listMonadPlus = monadPlus
  listIsString = isString
  -- ListT
  listTFunctor : ⦃ RawFunctor M ⦄ → RawFunctor (ListT M)
  listTFunctor ⦃ fun ⦄ = Trans.functor fun
  listTApplicative : ⦃ RawApplicative M ⦄ → RawApplicative (ListT M)
  listTApplicative ⦃ app ⦄ = Trans.applicative app
  listTMonad : ⦃ RawMonad M ⦄ → RawMonad (ListT M)
  listTMonad ⦃ mon ⦄ = Trans.monad mon

  List-≡-isDecEquivalence : {{IsDecEquivalence {A = A} _≡_}} → IsDecEquivalence {A = List A} _≡_
  List-≡-isDecEquivalence = isDecEquivalence (≡-dec _≟_)

  List-Lex-≤-isDecTotalOrder : {_≈_ : Rel A ℓ₁} {_≼_ : Rel A ℓ₂}
                             → {{IsDecTotalOrder _≈_ _≼_}}
                             → IsDecTotalOrder (Pointwise _≈_) (Lex-≤ _≈_ _≼_)
  List-Lex-≤-isDecTotalOrder {{≼-isDecTotalOrder}} = ≤-isDecTotalOrder ≼-isDecTotalOrder
