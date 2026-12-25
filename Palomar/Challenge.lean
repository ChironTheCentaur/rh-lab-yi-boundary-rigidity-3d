/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Yuchao Yi (arXiv:2612.02842) Theorem 1 — 3D Boundary Rigidity from Semidefinite Boundary Hessians
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace YiBoundaryRigidity3DChallenge
open MeasureTheory Metric Set Real Topology
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

structure IsCometric {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G
  symm : ∀ x u w, ⟪G x u, w⟫ = ⟪u, G x w⟫
  pos : ∀ x u, u ≠ 0 → 0 < ⟪u, G x u⟫

noncomputable def flatCometric (d : ℕ) : Ed d → Ed d →L[ℝ] Ed d :=
  fun _ => ContinuousLinearMap.id ℝ (Ed d)

noncomputable def metricHam {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (q : Phase d) : ℝ :=
  1 / 2 * ⟪q.2, G q.1 q.2⟫

noncomputable def momGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ (Ed d) (Ed d)))

noncomputable def posGrad {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm
    ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ (Ed d) (Ed d)))

noncomputable def hamField {d : ℕ} (H : Phase d → ℝ) (q : Phase d) : Phase d :=
  (momGrad H q, -posGrad H q)

noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) :=
  ⟨R, R + 1, hR, by linarith⟩

noncomputable def hamBump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def hamCutoffField {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * hamBump (H q)) • hamField H q

noncomputable def hamFlowEps {d : ℕ} (H : Phase d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField H hR (γ s)) s) t

noncomputable def metricNorm {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (p ξ : Ed d) : ℝ :=
  Real.sqrt ⟪ξ, G p ξ⟫

noncomputable def metricDir {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (p ξ : Ed d) : Ed d :=
  (metricNorm G p ξ)⁻¹ • ξ

noncomputable def metricExpEps {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (p ξ : Ed d) : Ed d :=
  (hamFlowEps (metricHam G) hR (metricNorm G p ξ) (p, metricDir G p ξ)).1

def metricPolarDomainEps {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (p : Ed d) (U : Set (Ed d)) : Set (Ed d) :=
  {ξ | ξ ≠ 0 ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, metricExpEps G hR p (s • ξ) ∈ U}

structure IsMetricSimpleOn {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (U : Set (Ed d)) : Prop where
  isOpen : IsOpen U
  subset_ball : U ⊆ closedBall 0 R
  bijOn : ∀ p ∈ U, BijOn (metricExpEps G hR p) (metricPolarDomainEps G hR p U) (U \ {p})
  surj : ∀ p ∈ U, ∀ ξ ∈ metricPolarDomainEps G hR p U,
    Function.Surjective (fderiv ℝ (metricExpEps G hR p) ξ)

def IsMetricConvexIn {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (U M : Set (Ed d)) : Prop :=
  ∀ y ∈ M, ∀ ζ ∈ metricPolarDomainEps G hR y U, metricExpEps G hR y ζ ∈ M →
    ∀ s ∈ Set.Ioc (0 : ℝ) 1, metricExpEps G hR y (s • ζ) ∈ M

noncomputable def metricPolarCalibEps {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (U : Set (Ed d)) (p y : Ed d) : ℝ :=
  metricNorm G p (Function.invFunOn (metricExpEps G hR p) (metricPolarDomainEps G hR p U) y)

noncomputable def metricInitCovectorEps {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (U : Set (Ed d)) (p z : Ed d) : Ed d :=
  metricDir G p (Function.invFunOn (metricExpEps G hR p) (metricPolarDomainEps G hR p U) z)

noncomputable def cometricInv {d : ℕ} (G : Ed d → Ed d →L[ℝ] Ed d) (p u : Ed d) : Ed d :=
  Classical.epsilon (fun v => G p v = u)

def IsImmersedChartOn {d : ℕ} (Sig : Set (Ed d)) (φ : Ed 2 → Ed d) (V : Set (Ed 2)) : Prop :=
  ContDiff ℝ 3 φ ∧ IsOpen V ∧ φ '' V ⊆ Sig ∧ ∀ w ∈ V, Function.Injective (fderiv ℝ φ w)

def IsImmersedChartCovered {d : ℕ} (Sig : Set (Ed d)) : Prop :=
  ∀ p ∈ Sig, ∃ φ : Ed 2 → Ed d, ∃ V : Set (Ed 2), IsImmersedChartOn Sig φ V ∧ IsPreconnected V ∧
    ∃ w0 ∈ V, φ w0 = p ∧ ∃ W ∈ 𝓝 p, W ∩ Sig ⊆ φ '' V

noncomputable def yiN {d : ℕ} (h : Ed d → ℝ) (p : Ed d) : Ed d :=
  (InnerProductSpace.toDual ℝ (Ed d)).symm (fderiv ℝ h p)

noncomputable def yiREps {d : ℕ} (G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (U : Set (Ed d)) (x y p' : Ed d) : ℝ :=
  metricPolarCalibEps G₂ hR U p' y - metricPolarCalibEps G₁ hR U p' x

def shiftChart {d m : ℕ} (φ : Ed m → Ed d) (w : Ed m) : Ed m → Ed d := fun v => φ (w + v)

def YiCondII {d m : ℕ} (G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d) {R : ℝ} (hR : 0 < R)
    (U M : Set (Ed d)) (φ : Ed m → Ed d) (K : Set (Ed m)) : Prop :=
  ∀ w ∈ K, ∀ x ∈ M, ∀ y ∈ M, x ≠ φ w → y ≠ φ w →
    (∀ v, fderiv ℝ (yiREps G₁ G₂ hR U x y) (φ w) (fderiv ℝ φ w v) = 0) →
    (∀ v, 0 ≤ fderiv ℝ (fderiv ℝ (fun v' => yiREps G₁ G₂ hR U x y (shiftChart φ w v'))) 0 v v) ∨
      (∀ v, fderiv ℝ (fderiv ℝ (fun v' => yiREps G₁ G₂ hR U x y (shiftChart φ w v'))) 0 v v ≤ 0)

noncomputable def hball : Ed 3 → ℝ := fun x => 1 - ‖x‖ ^ 2

/-- **Yuchao Yi (arXiv:2612.02842, Theorem 1, (ii) ⇒ (i)) in Dimension 3:**
let `G₁, G₂` be smooth cometrics on `ℝ³` simple on an open `U ⊆ closedBall 0 R`, and let `M ⊆ U` be
compact and geodesically convex for both metrics with preconnected `interior M` and `frontier M`.
Assume `frontier M` is covered by immersed `C³` charts, is cut out by a `C²` defining function `h`
(`h = 0`, `dh ≠ 0` on `∂M`) with inward gradient `yiN h`, the two induced boundary metrics agree on
`T_p ∂M`, every boundary-to-`M` geodesic is strictly inward (`hin1`, `hin2`), Yi's semidefinite
boundary Hessian condition (ii) (`YiCondII`) holds in every immersed chart of `∂M`, and at one base
chart point `p₀ = φ₀ 0` the inward unit conormals `ν₁, ν₂` launch geodesics entering `interior M`.
Then there exists a map `F : ℝ³ → ℝ³` which is continuous on `M`, equals the identity on `∂M`, is a
bijection `M → M` mapping `interior M` onto `interior M`, preserves every boundary distance function
`r₂(p, F x) = r₁(p, x)`, has `dF(x)` a linear isometry of dual metrics on `interior M`, and preserves
all interior distances `r₂(F x', F x) = r₁(x', x)` (zero auxiliary named inputs). -/
theorem yi_boundary_rigidity_3d {G₁ G₂ : Ed 3 → Ed 3 →L[ℝ] Ed 3}
    (hG₁ : IsCometric G₁) (hG₂ : IsCometric G₂) {R : ℝ} (hR : 0 < R)
    {U M : Set (Ed 3)} (hU₁ : IsMetricSimpleOn G₁ hR U) (hU₂ : IsMetricSimpleOn G₂ hR U)
    (hMc : IsCompact M) (hMU : M ⊆ U)
    (hM₁ : IsMetricConvexIn G₁ hR U M) (hM₂ : IsMetricConvexIn G₂ hR U M)
    {g₁ g₂ : AnisoMatR 3}
    (hg₁ : ∀ x v, (g₁ x).mulVec (G₁ x v).ofLp = v.ofLp)
    (hg₂ : ∀ x v, (g₂ x).mulVec (G₂ x v).ofLp = v.ofLp)
    (hΩc : IsPreconnected (interior M)) (hS : IsPreconnected (frontier M))
    (hcovI : IsImmersedChartCovered (frontier M)) {h : Ed 3 → ℝ}
    (hh : ∀ p ∈ frontier M, ContDiffAt ℝ 2 h p) (hh0 : ∀ p ∈ frontier M, h p = 0)
    (hhL : ∀ p ∈ frontier M, fderiv ℝ h p ≠ 0) {φ0 : Ed 2 → Ed 3} {V0 : Set (Ed 2)}
    (hφ0 : IsImmersedChartOn (frontier M) φ0 V0) (h00 : (0 : Ed 2) ∈ V0)
    (hnorm : ∀ v, (∀ u, ⟪v, fderiv ℝ φ0 0 u⟫ = 0) → ∃ c : ℝ, v = c • yiN h (φ0 0))
    (hbd : ∀ p ∈ frontier M, ∀ u, fderiv ℝ h p u = 0 →
      ⟪cometricInv G₁ p u, u⟫ = ⟪cometricInv G₂ p u, u⟫)
    (hin1 : ∀ p ∈ frontier M, ∀ x ∈ M, x ≠ p →
      0 < ⟪yiN h p, G₁ p (metricInitCovectorEps G₁ hR U p x)⟫)
    (hin2 : ∀ p ∈ frontier M, ∀ y ∈ M, y ≠ p →
      0 < ⟪yiN h p, G₂ p (metricInitCovectorEps G₂ hR U p y)⟫)
    (hII : ∀ φ V, IsImmersedChartOn (frontier M) φ V → YiCondII G₁ G₂ hR U M φ V)
    {ν1 ν2 : Ed 3} (hν1 : metricHam G₁ (φ0 0, ν1) = 1 / 2) (hν2 : metricHam G₂ (φ0 0, ν2) = 1 / 2)
    (hcon1 : ∀ u, ⟪ν1, fderiv ℝ φ0 0 u⟫ = 0) (hcon2 : ∀ u, ⟪ν2, fderiv ℝ φ0 0 u⟫ = 0)
    (hν1in : 0 < ⟪yiN h (φ0 0), G₁ (φ0 0) ν1⟫) (hν2in : 0 < ⟪yiN h (φ0 0), G₂ (φ0 0) ν2⟫)
    (hMray : ∃ τM > 0, ∀ s ∈ Set.Ioc 0 τM,
      (hamFlowEps (metricHam G₁) hR s (φ0 0, ν1)).1 ∈ interior M ∧
        (hamFlowEps (metricHam G₂) hR s (φ0 0, ν2)).1 ∈ interior M) :
    ∃ F : Ed 3 → Ed 3,
      (∀ x ∈ interior M, ∀ p ∈ frontier M,
        metricPolarCalibEps G₂ hR U p (F x) = metricPolarCalibEps G₁ hR U p x) ∧
      (∀ x ∈ interior M, ∀ α,
        metricNorm G₁ x (ContinuousLinearMap.adjoint (fderiv ℝ F x) α) = metricNorm G₂ (F x) α) ∧
      (∀ x ∈ interior M, ∀ x' ∈ interior M, x ≠ x' →
        F x ≠ F x' ∧
          metricPolarCalibEps G₂ hR U (F x') (F x) = metricPolarCalibEps G₁ hR U x' x) ∧
      F '' interior M = interior M ∧ ContinuousOn F M ∧
      (∀ p ∈ frontier M, F p = p) ∧ BijOn F M M := by
  sorry

/-- **Two-Metric Non-Trivial Witness for `yi_boundary_rigidity_3d` (`G₂ ≠ G₁`):**
There exists a smooth cometric `G₂` on `ℝ³` genuinely distinct from the flat Euclidean cometric
`G₁ = flatCometric 3` (`∃ x, G₂ x ≠ flatCometric 3 x`, obtained via a compactly supported shear
`Φ` supported in `ball 0 (1/2)`) such that `(G₁, G₂)` simultaneously satisfies EVERY geometric and
analytic hypothesis of `yi_boundary_rigidity_3d` on `M = closedBall 0 1 ⊆ U = ball 0 (3/2)`
(`R = 2`, `h(x) = 1 - ‖x‖²`): simplicity of `U`, geodesic convexity of `M`, immersed `C³` chart
cover of `S²`, strict inwardness for both `G₁` and `G₂`, and Yi's semidefinite boundary Hessian
condition (ii) in every immersed chart of `S²`. -/
theorem yi_boundary_rigidity_two_metric_witness :
    ∃ G₂ : Ed 3 → Ed 3 →L[ℝ] Ed 3,
      (∃ x : Ed 3, G₂ x ≠ flatCometric 3 x) ∧
      IsCometric (flatCometric 3) ∧ IsCometric G₂ ∧
      IsMetricSimpleOn (flatCometric 3) two_pos (ball (0 : Ed 3) (3 / 2)) ∧
      IsMetricSimpleOn G₂ two_pos (ball (0 : Ed 3) (3 / 2)) ∧
      IsMetricConvexIn (flatCometric 3) two_pos (ball (0 : Ed 3) (3 / 2)) (closedBall (0 : Ed 3) 1) ∧
      IsMetricConvexIn G₂ two_pos (ball (0 : Ed 3) (3 / 2)) (closedBall (0 : Ed 3) 1) ∧
      IsImmersedChartCovered (frontier (closedBall (0 : Ed 3) 1)) ∧
      (∀ p ∈ frontier (closedBall (0 : Ed 3) 1), ∀ x ∈ closedBall (0 : Ed 3) 1, x ≠ p →
        0 < ⟪yiN hball p, flatCometric 3 p
          (metricInitCovectorEps (flatCometric 3) two_pos (ball 0 (3 / 2)) p x)⟫ ∧
        0 < ⟪yiN hball p, G₂ p
          (metricInitCovectorEps G₂ two_pos (ball 0 (3 / 2)) p x)⟫) ∧
      (∀ φ V, IsImmersedChartOn (frontier (closedBall (0 : Ed 3) 1)) φ V →
        YiCondII (flatCometric 3) G₂ two_pos (ball 0 (3 / 2)) (closedBall 0 1) φ V) := by
  sorry

end YiBoundaryRigidity3DChallenge
end
