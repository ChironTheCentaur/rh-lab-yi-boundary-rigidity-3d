/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Differentiating an eikonal identity twice in a parameter

The algebraic core of Yi's Lemma 3.2 (arXiv 2612.02842): if a family of covectors `u t` has
constant `A`-length, `⟪u t, A (u t)⟫ = 1` for a symmetric operator `A`, then differentiating once
and twice in `t` gives

  `⟪u' t, A (u t)⟫ = 0`   and   `⟪u'' t, A (u t)⟫ = -⟪u' t, A (u' t)⟫`.

For `u t = ∇_z r(z, p + t a)` (the gradient in `z` of a distance function `r` to a boundary
point `p`, which satisfies the eikonal equation `|∇_z r|_{g⁻¹} = 1` for every `p`) this is
`⟨d_z r, d_z ∂²_a r⟩_{g*} = -|d_z ∂_a r|²_{g*}`, once mixed partials are swapped.
-/

@[expose] public section

open InnerProductSpace

namespace EikonalHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First derivative of an `A`-length for a symmetric `A`. -/
theorem hasDerivAt_inner_self_apply {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    {u : ℝ → E} {u' : E} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => ⟪u s, A (u s)⟫_ℝ) (2 * ⟪u', A (u t)⟫_ℝ) t := by
  have h : HasDerivAt (fun s => ⟪u s, A (u s)⟫_ℝ) (⟪u t, A u'⟫_ℝ + ⟪u', A (u t)⟫_ℝ) t :=
    hu.inner ℝ (A.hasFDerivAt.comp_hasDerivAt t hu)
  refine h.congr_deriv ?_
  have hs := hA (u t) u'
  simp only [ContinuousLinearMap.coe_coe] at hs
  rw [← hs, real_inner_comm]; ring

/-- **Eikonal identity, once.** Constant `A`-length forces `⟪u', A u⟫ = 0`. -/
theorem inner_deriv_eq_zero {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    {u : ℝ → E} {u' : E} {t : ℝ} (hu : HasDerivAt u u' t)
    (hc : ∀ᶠ s in nhds t, ⟪u s, A (u s)⟫_ℝ = 1) :
    ⟪u', A (u t)⟫_ℝ = 0 := by
  have h := hasDerivAt_inner_self_apply hA hu
  have h1 : HasDerivAt (fun s => ⟪u s, A (u s)⟫_ℝ) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (hc.mono fun s hs => hs)
  have := h.unique h1
  linarith

/-- **Eikonal identity, twice** (core of Yi, Lemma 3.2). If `⟪u s, A (u s)⟫ = 1` near `t`,
`u` has derivative `u'` near `t` and `u'` has derivative `u''` at `t`, then
`⟪u'' , A (u t)⟫ = -⟪u' t, A (u' t)⟫`. -/
theorem inner_second_deriv_eq_neg {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    {u u' : ℝ → E} {u'' : E} {t : ℝ}
    (hu : ∀ᶠ s in nhds t, HasDerivAt u (u' s) s) (hu' : HasDerivAt u' u'' t)
    (hc : ∀ᶠ s in nhds t, ⟪u s, A (u s)⟫_ℝ = 1) :
    ⟪u'', A (u t)⟫_ℝ = -⟪u' t, A (u' t)⟫_ℝ := by
  -- φ s = ⟪u' s, A (u s)⟫ vanishes near t, so its derivative at t vanishes.
  have hz : ∀ᶠ s in nhds t, ⟪u' s, A (u s)⟫_ℝ = 0 := by
    have hc' := hc.eventually_nhds
    filter_upwards [hu, hc'] with s hs hcs
    exact inner_deriv_eq_zero hA hs hcs
  have hut : HasDerivAt u (u' t) t := hu.self_of_nhds
  have hφ : HasDerivAt (fun s => ⟪u' s, A (u s)⟫_ℝ)
      (⟪u' t, A (u' t)⟫_ℝ + ⟪u'', A (u t)⟫_ℝ) t :=
    hu'.inner ℝ (A.hasFDerivAt.comp_hasDerivAt t hut)
  have h0 : HasDerivAt (fun s => ⟪u' s, A (u s)⟫_ℝ) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hz.mono fun s hs => hs)
  have := hφ.unique h0
  linarith

/-! ## Yi's Lemma 3.2 for a joint family `F (z, a)`

`F (z, a) = d_g(z, q(a))` along a boundary curve `q`. We only use: `F` is `C³` near the points
involved, and the eikonal identity `⟪∇_z F, G(z) ∇_z F⟫ = 1` holds for all `a` near `0`. -/

section Joint

variable [CompleteSpace E]

/-- Partial derivative in `z`, as a covector. -/
noncomputable def dz (F : E × ℝ → ℝ) (p : E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)

/-- Gradient in `z`. -/
noncomputable def gz (F : E × ℝ → ℝ) (p : E × ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (dz F p)

/-- Partial derivative in the parameter `a`. -/
noncomputable def da (F : E × ℝ → ℝ) (p : E × ℝ) : ℝ := fderiv ℝ F p (0, 1)

omit [CompleteSpace E] in
/-- **Mixed partials commute**: `∂_a (d_z F) = d_z (∂_a F)` for a `C²` function. -/
theorem hasDerivAt_dz {F : E × ℝ → ℝ} {z : E} {a : ℝ} (hF : ContDiffAt ℝ 2 F (z, a)) :
    HasDerivAt (fun b => dz F (z, b)) (dz (da F) (z, a)) a := by
  have hF1 : ContDiffAt ℝ 1 (fderiv ℝ F) (z, a) := hF.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (z, a)) (z, a) :=
    (hF1.differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun b : ℝ => ((z, b) : E × ℝ)) ((0 : E), (1 : ℝ)) a :=
    (hasDerivAt_const a z).prodMk (hasDerivAt_id a)
  have h1 : HasDerivAt (fderiv ℝ F ∘ fun b : ℝ => ((z, b) : E × ℝ))
      (fderiv ℝ (fderiv ℝ F) (z, a) ((0 : E), (1 : ℝ))) a :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ F) (f := fun b : ℝ => ((z, b) : E × ℝ)) a hD hl
  have h2 := h1.clm_comp (hasDerivAt_const a (ContinuousLinearMap.inl ℝ E ℝ))
  simp only [ContinuousLinearMap.comp_zero, add_zero] at h2
  refine (h2.congr_deriv ?_)
  -- symmetry of the second derivative
  have hsym : IsSymmSndFDerivAt ℝ F (z, a) :=
    hF.isSymmSndFDerivAt (by simp)
  ext v
  have hda0 := (hD.clm_apply (hasFDerivAt_const ((0 : E), (1 : ℝ)) (z, a))).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add] at hda0
  simp only [dz, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.inl_apply]
  change _ = fderiv ℝ (fun y => (fderiv ℝ F y) ((0 : E), (1 : ℝ))) (z, a) (v, 0)
  rw [hda0, ContinuousLinearMap.flip_apply]
  exact hsym (0, 1) (v, 0)

/-- The `z`-gradient moves with the `z`-gradient of `∂_a F`. -/
theorem hasDerivAt_gz {F : E × ℝ → ℝ} {z : E} {a : ℝ} (hF : ContDiffAt ℝ 2 F (z, a)) :
    HasDerivAt (fun b => gz F (z, b)) (gz (da F) (z, a)) a := by
  have h := hasDerivAt_dz hF
  have hL :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
      (x := dz F (z, a))
  exact hL.comp_hasDerivAt a h

omit [CompleteSpace E] in
lemma contDiffAt_da {F : E × ℝ → ℝ} {n : ℕ} {p : E × ℝ} (hF : ContDiffAt ℝ (n + 1) F p) :
    ContDiffAt ℝ n (da F) p := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ F) p := hF.fderiv_right (m := n) (by exact_mod_cast le_rfl)
  exact h1.clm_apply contDiffAt_const

/-- **Yi, Lemma 3.2, pointwise identity.** If `F` is `C³`, `G z` is symmetric, and
`⟪∇_z F, G z ∇_z F⟫ = 1` at `(z, b)` for all `b` near `a`, then
`⟪∇_z ∂²_a F, G z ∇_z F⟫ = -⟪∇_z ∂_a F, G z ∇_z ∂_a F⟫` at `(z, a)`. -/
theorem eikonal_hessian_identity {F : E × ℝ → ℝ} {z : E} {a : ℝ} (hF : ContDiffAt ℝ 3 F (z, a))
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (heik : ∀ᶠ b in nhds a, ⟪gz F (z, b), A (gz F (z, b))⟫_ℝ = 1) :
    ⟪gz (da (da F)) (z, a), A (gz F (z, a))⟫_ℝ
      = -⟪gz (da F) (z, a), A (gz (da F) (z, a))⟫_ℝ := by
  have hev : ∀ᶠ b in nhds a, ContDiffAt ℝ 2 F (z, b) := by
    have h1 := (hF.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).eventually (by simp)
    have hc : Continuous fun b : ℝ => ((z, b) : E × ℝ) := by fun_prop
    exact hc.continuousAt.eventually h1
  have hFa : ContDiffAt ℝ 2 (da F) (z, a) := contDiffAt_da (n := 2) hF
  exact inner_second_deriv_eq_neg hA (hev.mono fun b hb => hasDerivAt_gz hb)
    (hasDerivAt_gz hFa) heik

/-- **Yi, Lemma 3.2 (monotonicity along the ray).** Let `c` be a curve with
`c' s = G (c s) (∇_z F (c s, a))` (the unit-speed geodesic dual to `d_z F`), and let the eikonal
identity hold near `a` at the point `c s`. Then `s ↦ ∂²_a F (c s, a)` has derivative
`-⟪∇_z ∂_a F, G ∇_z ∂_a F⟫` at `s`; it is `< 0` when `G` is positive definite and
`∇_z ∂_a F ≠ 0`. -/
theorem hasDerivAt_hessian_along {F : E × ℝ → ℝ} (G : E → E →L[ℝ] E)
    (hG : ∀ z, ((G z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) {c : ℝ → E} {a s : ℝ}
    (hF : ContDiffAt ℝ 3 F (c s, a))
    (hc : HasDerivAt c (G (c s) (gz F (c s, a))) s)
    (heik : ∀ᶠ b in nhds a, ⟪gz F (c s, b), G (c s) (gz F (c s, b))⟫_ℝ = 1) :
    HasDerivAt (fun s' => da (da F) (c s', a))
      (-⟪gz (da F) (c s, a), G (c s) (gz (da F) (c s, a))⟫_ℝ) s := by
  have hFaa : ContDiffAt ℝ 1 (da (da F)) (c s, a) :=
    contDiffAt_da (n := 1) (contDiffAt_da (n := 2) hF)
  have hD : HasFDerivAt (da (da F)) (fderiv ℝ (da (da F)) (c s, a)) (c s, a) :=
    (hFaa.differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun s' => ((c s', a) : E × ℝ)) (G (c s) (gz F (c s, a)), (0 : ℝ)) s :=
    hc.prodMk (hasDerivAt_const s a)
  have h := hD.comp_hasDerivAt s hl
  refine h.congr_deriv ?_
  rw [← eikonal_hessian_identity hF (hG (c s)) heik]
  have : fderiv ℝ (da (da F)) (c s, a) (G (c s) (gz F (c s, a)), 0)
      = dz (da (da F)) (c s, a) (G (c s) (gz F (c s, a))) := by
    simp [dz]
  rw [this]
  change _ = ⟪(InnerProductSpace.toDual ℝ E).symm (dz (da (da F)) (c s, a)), _⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply]

end Joint

/-- Strict sign: with `G` positive definite and `∇_z ∂_a F ≠ 0`, the derivative is negative. -/
theorem hessian_deriv_neg {A : E →L[ℝ] E} (hpos : ∀ v, v ≠ 0 → 0 < ⟪v, A v⟫_ℝ) {w : E}
    (hw : w ≠ 0) : -⟪w, A w⟫_ℝ < 0 := by
  linarith [hpos w hw]

end EikonalHessian
