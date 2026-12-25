/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A hypersurface with a defining function: tangent cone, charts, Lagrange Hessian (BR3, W3b-3)

Let `S` lie in the zero set of a differentiable `h : E → ℝ` with `Dh(p) ≠ 0` (a *defining
function*, e.g. `M = {h ≥ 0}` with `∂M = {h = 0}` regular).

* `tangentConeAt_subset_ker`: the tangent cone of `S` at `p ∈ S` lies in `ker Dh(p)`.
* `range_fderiv_le_ker`: a chart `φ` with `h ∘ φ = 0` near `w` has `range Dφ(w) ≤ ker Dh(φ w)`.
* `range_fderiv_eq_ker`: with `Dφ(w)` injective and `dim F + 1 = dim E`, equality.
* `tangentConeAt_subset_range_fderiv`: so the tangent cone of `S` lies in the chart's range.
* `fderiv_fderiv_comp_apply`: the second-order chain rule
  `D²(f ∘ φ)(w)(v, v) = D²f(Dφ v, Dφ v) + Df(D²φ(v, v))`.
* `isCriticalZero_comp_iff`: `w` is a critical zero of `f ∘ φ` (zero differential and zero
  Hessian) iff `p = φ w` is a **Lagrange critical zero** of `f` on `{h = 0}`: `Df(p) = c • Dh(p)`
  and `D²f(p) = c • D²h(p)` on `ker Dh(p)`. The right side does not mention the chart.

Mathlib-only.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Calculus.DefiningFunction

open Filter Topology Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The tangent cone of a subset of a level set lies in the kernel of the differential.** -/
theorem tangentConeAt_subset_ker {S : Set E} {h : E → ℝ} {p : E} {L : E →L[ℝ] ℝ}
    (hS : ∀ q ∈ S, h q = 0) (hp : p ∈ S) (hh : HasFDerivAt h L p) :
    tangentConeAt ℝ S p ⊆ LinearMap.ker (L : E →ₗ[ℝ] ℝ) := by
  intro v hv
  have h0 : HasFDerivWithinAt h (0 : E →L[ℝ] ℝ) S p :=
    (hasFDerivWithinAt_const (0 : ℝ) p S).congr (fun q hq => hS q hq) (hS p hp)
  have := hh.hasFDerivWithinAt.unique_on h0 hv
  simpa using this

/-- **A chart into the level set has its range in the kernel of the differential.** -/
theorem range_fderiv_le_ker {φ : F → E} {h : E → ℝ} {w : F} (hφ : DifferentiableAt ℝ φ w)
    (hh : DifferentiableAt ℝ h (φ w)) (h0 : ∀ᶠ w' in 𝓝 w, h (φ w') = 0) :
    LinearMap.range (fderiv ℝ φ w : F →ₗ[ℝ] E) ≤
      LinearMap.ker (fderiv ℝ h (φ w) : E →ₗ[ℝ] ℝ) := by
  rintro _ ⟨u, rfl⟩
  have hc : fderiv ℝ (fun w' => h (φ w')) w = (fderiv ℝ h (φ w)).comp (fderiv ℝ φ w) :=
    fderiv_comp w hh hφ
  have hz : fderiv ℝ (fun w' => h (φ w')) w = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq
      (show (fun w' => h (φ w')) =ᶠ[𝓝 w] fun _ => (0 : ℝ) from h0)]
    exact fderiv_const_apply _
  rw [hz] at hc
  have := congrArg (fun T : F →L[ℝ] ℝ => T u) hc
  simpa using this.symm

/-- **Equality of range and kernel by dimension.** -/
theorem range_eq_ker_of_finrank [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {A : F →L[ℝ] E} {L : E →L[ℝ] ℝ} (hA : Function.Injective A) (hL : L ≠ 0)
    (hdim : Module.finrank ℝ F + 1 = Module.finrank ℝ E)
    (hle : LinearMap.range (A : F →ₗ[ℝ] E) ≤ LinearMap.ker (L : E →ₗ[ℝ] ℝ)) :
    LinearMap.range (A : F →ₗ[ℝ] E) = LinearMap.ker (L : E →ₗ[ℝ] ℝ) := by
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 : Module.finrank ℝ (LinearMap.range (A : F →ₗ[ℝ] E)) = Module.finrank ℝ F :=
    LinearMap.finrank_range_of_inj hA
  have hsurj : LinearMap.range (L : E →ₗ[ℝ] ℝ) = ⊤ := by
    obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hL (ContinuousLinearMap.ext hcon)
    rw [eq_top_iff]
    rintro t -
    refine ⟨(t / L u) • u, ?_⟩
    simp [div_mul_cancel₀ t hu]
  have h2 := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[ℝ] ℝ)
  rw [hsurj, finrank_top, Module.finrank_self] at h2
  omega

/-- **The tangent cone of the level set lies in the range of an injective chart.** For `S ⊆ {h = 0}`
with `Dh(p) ≠ 0`, a chart `φ` with `φ w = p`, `h ∘ φ = 0` near `w`, `Dφ(w)` injective and
`dim F + 1 = dim E`: `tangentConeAt S p ⊆ range Dφ(w)`. -/
theorem tangentConeAt_subset_range_fderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {S : Set E} {h : E → ℝ} {φ : F → E} {w : F} (hS : ∀ q ∈ S, h q = 0) (hp : φ w ∈ S)
    (hh : DifferentiableAt ℝ h (φ w)) (hL : fderiv ℝ h (φ w) ≠ 0)
    (hφ : DifferentiableAt ℝ φ w) (h0 : ∀ᶠ w' in 𝓝 w, h (φ w') = 0)
    (hinj : Function.Injective (fderiv ℝ φ w))
    (hdim : Module.finrank ℝ F + 1 = Module.finrank ℝ E) :
    tangentConeAt ℝ S (φ w) ⊆ LinearMap.range (fderiv ℝ φ w : F →ₗ[ℝ] E) := by
  rw [range_eq_ker_of_finrank hinj hL hdim (range_fderiv_le_ker hφ hh h0)]
  exact tangentConeAt_subset_ker hS hp hh.hasFDerivAt

/-- A real functional vanishing on the kernel of a nonzero one is a multiple of it. -/
theorem exists_eq_smul_of_ker_le {f L : E →L[ℝ] ℝ} (hL : L ≠ 0)
    (hle : ∀ u, L u = 0 → f u = 0) : ∃ c : ℝ, f = c • L := by
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hL (ContinuousLinearMap.ext hcon)
  refine ⟨f u / L u, ContinuousLinearMap.ext fun v => ?_⟩
  have hk : L (v - (L v / L u) • u) = 0 := by
    simp [map_sub, map_smul, div_mul_cancel₀ _ hu]
  have := hle _ hk
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  change f v = (f u / L u) * L v
  rw [this]
  field_simp

/-- **Second-order chain rule.** If `f` is `C²` at `φ w` and `φ` is `C²` at `w`,
`D²(f ∘ φ)(w)(v, v') = D²f(φ w)(Dφ v, Dφ v') + Df(φ w)(D²φ(w)(v, v'))`. -/
theorem fderiv_fderiv_comp_apply {f : E → ℝ} {φ : F → E} {w : F}
    (hf : ContDiffAt ℝ 2 f (φ w)) (hφ : ContDiffAt ℝ 2 φ w) (v v' : F) :
    fderiv ℝ (fderiv ℝ (fun w' => f (φ w'))) w v v' =
      fderiv ℝ (fderiv ℝ f) (φ w) (fderiv ℝ φ w v) (fderiv ℝ φ w v') +
        fderiv ℝ f (φ w) (fderiv ℝ (fderiv ℝ φ) w v v') := by
  have hgev : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ f (φ y) := by
    have h1 : ∀ᶠ z in 𝓝 (φ w), DifferentiableAt ℝ f z :=
      (hf.eventually (by simp)).mono fun z (hz : ContDiffAt ℝ 2 f z) =>
        hz.differentiableAt (by norm_num)
    exact hφ.continuousAt.eventually h1
  have hτev : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by simp)).mono fun y (hy : ContDiffAt ℝ 2 φ y) =>
      hy.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun w' => f (φ w')) =ᶠ[𝓝 w]
      fun y => (fderiv ℝ f (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hgev, hτev] with y h1 h2 using fderiv_comp (g := f) (f := φ) y h1 h2
  rw [heq.fderiv_eq]
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ f) (φ w) := hf.fderiv_right (m := 1) (by norm_num)
  have hτ1 : ContDiffAt ℝ 1 (fderiv ℝ φ) w := hφ.fderiv_right (m := 1) (by norm_num)
  have hc : HasFDerivAt (fun y => fderiv ℝ f (φ y))
      ((fderiv ℝ (fderiv ℝ f) (φ w)).comp (fderiv ℝ φ w)) w :=
    (hg1.differentiableAt one_ne_zero).hasFDerivAt.comp w
      ((hφ.differentiableAt (by norm_num)).hasFDerivAt)
  have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) w) w :=
    (hτ1.differentiableAt one_ne_zero).hasFDerivAt
  have h := hc.clm_comp hd
  rw [h.fderiv]
  simp [add_comm]

/-- If `h ∘ φ = 0` near `w`, then `D²h(Dφ v, Dφ v) + Dh(D²φ(v, v)) = 0`. -/
theorem fderiv_fderiv_comp_eq_zero {h : E → ℝ} {φ : F → E} {w : F}
    (hh : ContDiffAt ℝ 2 h (φ w)) (hφ : ContDiffAt ℝ 2 φ w)
    (h0 : ∀ᶠ w' in 𝓝 w, h (φ w') = 0) (v : F) :
    fderiv ℝ (fderiv ℝ h) (φ w) (fderiv ℝ φ w v) (fderiv ℝ φ w v) +
      fderiv ℝ h (φ w) (fderiv ℝ (fderiv ℝ φ) w v v) = 0 := by
  rw [← fderiv_fderiv_comp_apply hh hφ v v]
  have h1 : fderiv ℝ (fun w' => h (φ w')) =ᶠ[𝓝 w] fun _ => 0 := by
    have h0' : ∀ᶠ w' in 𝓝 w, ∀ᶠ w'' in 𝓝 w', h (φ w'') = 0 := h0.eventually_nhds
    filter_upwards [h0'] with w' hw'
    rw [Filter.EventuallyEq.fderiv_eq
      (show (fun w'' => h (φ w'')) =ᶠ[𝓝 w'] fun _ => (0 : ℝ) from hw')]
    exact fderiv_const_apply _
  rw [h1.fderiv_eq]
  simp

/-- **Lagrange critical zero** of `f` on the level set `{h = 0}` at `p`: `Df(p) = c • Dh(p)` and
the Lagrange Hessian `D²f(p) − c • D²h(p)` vanishes on `ker Dh(p)`. Chart-free. -/
def IsLagrangeCriticalZero (f h : E → ℝ) (p : E) : Prop :=
  ∃ c : ℝ, fderiv ℝ f p = c • fderiv ℝ h p ∧
    ∀ u, fderiv ℝ h p u = 0 → fderiv ℝ (fderiv ℝ f) p u u = c * fderiv ℝ (fderiv ℝ h) p u u

/-- **Critical zeros in a chart are the Lagrange critical zeros.** Let `h ∘ φ = 0` near `w`,
`Dh(φ w) ≠ 0`, and `range Dφ(w) = ker Dh(φ w)`. Then `D(f ∘ φ)(w) = 0` and `D²(f ∘ φ)(w) = 0`
iff `φ w` is a Lagrange critical zero of `f` on `{h = 0}`. -/
theorem isCriticalZero_comp_iff {f h : E → ℝ} {φ : F → E} {w : F}
    (hf : ContDiffAt ℝ 2 f (φ w)) (hh : ContDiffAt ℝ 2 h (φ w)) (hφ : ContDiffAt ℝ 2 φ w)
    (h0 : ∀ᶠ w' in 𝓝 w, h (φ w') = 0) (hL : fderiv ℝ h (φ w) ≠ 0)
    (hrange : LinearMap.range (fderiv ℝ φ w : F →ₗ[ℝ] E) =
      LinearMap.ker (fderiv ℝ h (φ w) : E →ₗ[ℝ] ℝ)) :
    (fderiv ℝ (fun w' => f (φ w')) w = 0 ∧
        ∀ v, fderiv ℝ (fderiv ℝ (fun w' => f (φ w'))) w v v = 0) ↔
      IsLagrangeCriticalZero f h (φ w) := by
  have hfd : DifferentiableAt ℝ f (φ w) := hf.differentiableAt (by norm_num)
  have hφd : DifferentiableAt ℝ φ w := hφ.differentiableAt (by norm_num)
  have hD : fderiv ℝ (fun w' => f (φ w')) w = (fderiv ℝ f (φ w)).comp (fderiv ℝ φ w) :=
    fderiv_comp w hfd hφd
  have hmem : ∀ u, fderiv ℝ h (φ w) u = 0 ↔ ∃ v, fderiv ℝ φ w v = u := by
    intro u
    have := congrArg (fun K : Submodule ℝ E => u ∈ K) hrange
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this
    exact (Iff.of_eq this).symm
  -- the Hessian of `f ∘ φ` in Lagrange form, given `Df = c Dh`
  have hhess : ∀ c : ℝ, fderiv ℝ f (φ w) = c • fderiv ℝ h (φ w) → ∀ v,
      fderiv ℝ (fderiv ℝ (fun w' => f (φ w'))) w v v =
        fderiv ℝ (fderiv ℝ f) (φ w) (fderiv ℝ φ w v) (fderiv ℝ φ w v) -
          c * fderiv ℝ (fderiv ℝ h) (φ w) (fderiv ℝ φ w v) (fderiv ℝ φ w v) := by
    intro c hc v
    have h2 := fderiv_fderiv_comp_eq_zero hh hφ h0 v
    rw [fderiv_fderiv_comp_apply hf hφ v v, hc]
    change _ + c * _ = _
    linear_combination c * h2
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_of_ker_le hL fun u hu => by
      obtain ⟨v, rfl⟩ := (hmem u).1 hu
      have := congrArg (fun T : F →L[ℝ] ℝ => T v) (hD.symm.trans h1)
      simpa using this
    refine ⟨c, hc, fun u hu => ?_⟩
    obtain ⟨v, rfl⟩ := (hmem u).1 hu
    have := hhess c hc v
    rw [h2 v] at this
    linarith
  · rintro ⟨c, hc, h2⟩
    refine ⟨?_, fun v => ?_⟩
    · rw [hD]
      ext v
      rw [ContinuousLinearMap.comp_apply, hc]
      have hz : fderiv ℝ h (φ w) (fderiv ℝ φ w v) = 0 := (hmem _).2 ⟨v, rfl⟩
      change c * fderiv ℝ h (φ w) (fderiv ℝ φ w v) = 0
      rw [hz, mul_zero]
    · rw [hhess c hc v, h2 _ ((hmem _).2 ⟨v, rfl⟩), sub_self]

end MathlibExt.Analysis.Calculus.DefiningFunction
