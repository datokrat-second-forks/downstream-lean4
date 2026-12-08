/-
Copyright (c) 2024 Sophie Morel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sophie Morel
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Multilinear.DFinsupp

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Multilinear maps from direct sums

This file describes multilinear maps on direct sums.

## Main results

* `MultilinearMap.fromDirectSumEquiv` : If `ι` is a `Fintype`, `κ i` is a family of types
  indexed by `ι` and we are given an `R`-module `M i j` for every `i : ι` and `j : κ i`, this is
  the linear equivalence between `Π p : (i : ι) → κ i, (Π i, M i (p i)) →ₘₛₗ[σ] M'` and
  `(Π i, ⨁ j : κ i, M i j) →ₘₛₗ[σ] M'`.
-/

@[expose] public section

namespace MultilinearMap

open DirectSum

variable {R S ι M' : Type*} {κ : ι → Type*} {M : (i : ι) → κ i → Type*}
variable [Semiring R] [CommSemiring S] {σ : R →+* S}
variable [∀ i j, AddCommMonoid (M i j)] [∀ i j, Module R (M i j)] [AddCommMonoid M'] [Module S M']

/-- Two multilinear maps from direct sums are equal if they agree on the generators. -/
@[ext]
theorem directSum_ext [Finite ι] [(i : ι) → DecidableEq (κ i)]
    ⦃f g : (Π i, ⨁ j : κ i, M i j) →ₘₛₗ[σ] M'⦄
    (h : ∀ p : (i : ι) → κ i,
      f.compLinearMap (fun i => DirectSum.lof _ _ _ (p i)) =
      g.compLinearMap (fun i => DirectSum.lof _ _ _ (p i))) : f = g :=
  (LinearEquiv.multilinearMapCongrLeft fun i ↦ (DirectSum.linearEquiv R (M i)).symm).injective <|
    dfinsupp_ext h

variable [DecidableEq ι]

/-- The linear equivalence between families indexed by `p : Π i : ι, κ i` of multilinear maps
on the `fun i ↦ M i (p i)` and the space of multilinear map on `fun i ↦ ⨁ j : κ i, M i j`. -/
noncomputable def fromDirectSumEquiv [Finite ι] :
    ((p : (i : ι) → κ i) → (Π i, M i (p i)) →ₘₛₗ[σ] M') ≃ₗ[S] (Π i, ⨁ j : κ i, M i j) →ₘₛₗ[σ] M' :=
  haveI : Fintype ι := Fintype.ofFinite ι
  haveI : (i : ι) → DecidableEq (κ i) := fun i ↦ Classical.typeDecidableEq (κ i)
  fromDFinsuppEquiv _ _ ≪≫ₗ
    LinearEquiv.multilinearMapCongrLeft fun i ↦ DirectSum.linearEquiv R (M i)

@[simp]
theorem fromDirectSumEquiv_lof [Finite ι] [(i : ι) → DecidableEq (κ i)]
    (f : (p : (i : ι) → κ i) → (Π i, M i (p i)) →ₘₛₗ[σ] M')
    (p : (i : ι) → κ i) (x : (i : ι) → M i (p i)) :
    fromDirectSumEquiv f (fun i => lof R _ _ _ (x i)) = f p x := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [fromDirectSumEquiv, LinearEquiv.trans_apply, LinearEquiv.multilinearMapCongrLeft_apply,
    compLinearMap_apply]
  convert! fromDFinsuppEquiv_single (R := R) f p x

/-- Prefer using `fromDirectSumEquiv_lof` where possible. -/
theorem fromDirectSumEquiv_apply [Fintype ι] [(i : ι) → DecidableEq (κ i)]
    [Π i (j : κ i) (x : M i j), Decidable (x ≠ 0)]
    (f : (p : (i : ι) → κ i) → (Π i, M i (p i)) →ₘₛₗ[σ] M') (x : ⨁ i, ⨁ (j : κ i), M i j) :
    fromDirectSumEquiv f x =
      ∑ p ∈ Fintype.piFinset (fun i ↦ (x i).support), f p (fun i ↦ x i (p i)) := by
  rw [fromDirectSumEquiv, LinearEquiv.trans_apply, LinearEquiv.multilinearMapCongrLeft_apply,
    compLinearMap_apply]
  convert! fromDFinsuppEquiv_apply (R := R) f fun i ↦ (x i).toDFinsupp

@[simp]
theorem fromDirectSumEquiv_symm_apply [Finite ι] [(i : ι) → DecidableEq (κ i)]
    (f : (Π i, ⨁ j : κ i, M i j) →ₘₛₗ[σ] M') (p : (i : ι) → κ i) :
    fromDirectSumEquiv.symm f p = f.compLinearMap (fun i ↦ DirectSum.lof _ _ _ (p i)) := by
  suffices fromDirectSumEquiv.symm f = fun p ↦ f.compLinearMap fun i ↦ lof _ _ _ (p i) from
    congrFun this p
  rw [LinearEquiv.symm_apply_eq]
  exact directSum_ext fun q ↦ MultilinearMap.ext fun x ↦ by simp

end MultilinearMap
