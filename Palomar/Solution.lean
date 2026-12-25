/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.YiTheorem1Final3D
import MathlibExt.Analysis.Scattering.YiFlatBallWitness3D
import MathlibExt.Analysis.Scattering.YiTwistBallWitness3D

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

section Bridge

private lemma toExtCometric {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d} (hG : IsCometric G) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G :=
  ⟨hG.smooth, hG.symm, hG.pos⟩

private lemma hamFlowEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    hamFlowEps (metricHam G) hR t q =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG hR t q := by
  set hH := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.contDiff_metricHam hG.smooth
  set hc := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCoerciveOn_metricHam hG R
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (hamCutoffField (metricHam G) hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow hH hR hc s q,
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_zero hH hR hc q,
      fun s => MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_hasDerivAt hH hR hc q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.hamFlow_unique hH hR hc hspec.1 hspec.2 t

private lemma metricExpEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (p : Ed d) :
    metricExpEps G hR p = MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricExp hG hR p := by
  funext ξ
  exact congrArg Prod.fst (hamFlowEps_eq hG hR (metricNorm G p ξ) (p, metricDir G p ξ))

private lemma metricPolarDomainEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (p : Ed d) (U : Set (Ed d)) :
    metricPolarDomainEps G hR p U =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarDomain hG hR p U := by
  ext ξ
  simp only [metricPolarDomainEps, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarDomain,
    metricExpEps_eq hG hR p]

private lemma metricPolarCalibEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) (p y : Ed d) :
    metricPolarCalibEps G hR U p y =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarCalib hG hR U p y := by
  simp only [metricPolarCalibEps, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricPolarCalib,
    metricExpEps_eq hG hR p, metricPolarDomainEps_eq hG hR p U]
  rfl

private lemma metricInitCovectorEps_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) (p z : Ed d) :
    metricInitCovectorEps G hR U p z =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricInitCovector hG hR U p z := by
  simp only [metricInitCovectorEps, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricInitCovector,
    metricExpEps_eq hG hR p, metricPolarDomainEps_eq hG hR p U]
  rfl

private lemma yiREps_eq {d : ℕ} {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G₁)
    (hG₂ : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G₂)
    {R : ℝ} (hR : 0 < R) (U : Set (Ed d)) (x y : Ed d) :
    yiREps G₁ G₂ hR U x y =
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiR hG₁ hG₂ hR U x y := by
  funext p'
  simp only [yiREps, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiR,
    metricPolarCalibEps_eq hG₁ hR U p' x, metricPolarCalibEps_eq hG₂ hR U p' y]

private lemma cometricInv_eq {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G) (p u : Ed d) :
    cometricInv G p u =
      (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.cometricEquiv hG p).symm u := by
  let e := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.cometricEquiv hG p
  have h1 : G p (e.symm u) = u := by
    change e (e.symm u) = u
    exact e.apply_symm_apply u
  have hex : ∃ v : Ed d, G p v = u := ⟨e.symm u, h1⟩
  have hspec : G p (cometricInv G p u) = u := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.injective_cometric hG p (hspec.trans h1.symm)

private lemma toExtSimple {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) {U : Set (Ed d)} (hU : IsMetricSimpleOn G hR U) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsMetricSimpleOn hG hR U := by
  refine ⟨hU.isOpen, hU.subset_ball, fun p hp => ?_, fun p hp ξ hξ => ?_⟩
  · have hb := hU.bijOn p hp
    rwa [metricExpEps_eq hG hR p, metricPolarDomainEps_eq hG hR p U] at hb
  · have hs := hU.surj p hp ξ (by rwa [metricPolarDomainEps_eq hG hR p U])
    rwa [metricExpEps_eq hG hR p] at hs

private lemma fromExtSimple {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) {U : Set (Ed d)}
    (hU : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsMetricSimpleOn hG hR U) :
    IsMetricSimpleOn G hR U := by
  refine ⟨hU.isOpen, hU.subset_ball, fun p hp => ?_, fun p hp ξ hξ => ?_⟩
  · have hb := hU.bijOn p hp
    rwa [← metricExpEps_eq hG hR p, ← metricPolarDomainEps_eq hG hR p U] at hb
  · have hs := hU.surj p hp ξ (by rwa [← metricPolarDomainEps_eq hG hR p U])
    rwa [← metricExpEps_eq hG hR p] at hs

private lemma toExtConvex {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) {U M : Set (Ed d)} (hM : IsMetricConvexIn G hR U M) :
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsMetricConvexIn hG hR U M := by
  intro y hy ζ hζ hmem s hs
  have h1 := hM y hy ζ (by rwa [metricPolarDomainEps_eq hG hR y U])
    (by rwa [metricExpEps_eq hG hR y]) s hs
  rwa [metricExpEps_eq hG hR y] at h1

private lemma fromExtConvex {d : ℕ} {G : Ed d → Ed d →L[ℝ] Ed d}
    (hG : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G)
    {R : ℝ} (hR : 0 < R) {U M : Set (Ed d)}
    (hM : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsMetricConvexIn hG hR U M) :
    IsMetricConvexIn G hR U M := by
  intro y hy ζ hζ hmem s hs
  have h1 := hM y hy ζ (by rwa [← metricPolarDomainEps_eq hG hR y U])
    (by rwa [← metricExpEps_eq hG hR y]) s hs
  rwa [← metricExpEps_eq hG hR y] at h1

private lemma yiCondII_iff {d m : ℕ} {G₁ G₂ : Ed d → Ed d →L[ℝ] Ed d}
    (hG₁ : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G₁)
    (hG₂ : MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsCometric G₂)
    {R : ℝ} (hR : 0 < R) (U M : Set (Ed d)) (φ : Ed m → Ed d) (K : Set (Ed m)) :
    YiCondII G₁ G₂ hR U M φ K ↔
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiCondII hG₁ hG₂ hR U M φ K := by
  simp only [YiCondII, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiCondII,
    yiREps_eq hG₁ hG₂ hR U]
  rfl

end Bridge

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
  let hG₁' := toExtCometric hG₁
  let hG₂' := toExtCometric hG₂
  have hbd' : ∀ p ∈ frontier M, ∀ u, fderiv ℝ h p u = 0 →
      ⟪(MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.cometricEquiv hG₁' p).symm u, u⟫ =
        ⟪(MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.cometricEquiv hG₂' p).symm u, u⟫ := by
    intro p hp u hu
    rw [← cometricInv_eq hG₁' p u, ← cometricInv_eq hG₂' p u]
    exact hbd p hp u hu
  have hin1' : ∀ p ∈ frontier M, ∀ x ∈ M, x ≠ p →
      0 < ⟪MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiN h p,
        G₁ p (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricInitCovector hG₁' hR U p x)⟫ := by
    intro p hp x hx hne
    rw [← metricInitCovectorEps_eq hG₁' hR U p x]
    exact hin1 p hp x hx hne
  have hin2' : ∀ p ∈ frontier M, ∀ y ∈ M, y ≠ p →
      0 < ⟪MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiN h p,
        G₂ p (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricInitCovector hG₂' hR U p y)⟫ := by
    intro p hp y hy hne
    rw [← metricInitCovectorEps_eq hG₂' hR U p y]
    exact hin2 p hp y hy hne
  have hII' : ∀ φ V, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.IsImmersedChartOn (frontier M) φ V →
      MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiCondII hG₁' hG₂' hR U M φ V :=
    fun φ V hφ => (yiCondII_iff hG₁' hG₂' hR U M φ V).mp (hII φ V hφ)
  have hMray' : ∃ τM > 0, ∀ s ∈ Set.Ioc 0 τM,
      (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG₁' hR s (φ0 0, ν1)).1 ∈ interior M ∧
        (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.metricFlow hG₂' hR s (φ0 0, ν2)).1 ∈ interior M := by
    obtain ⟨τM, hτM, hr⟩ := hMray
    refine ⟨τM, hτM, fun s hs => ?_⟩
    rw [← hamFlowEps_eq hG₁' hR, ← hamFlowEps_eq hG₂' hR]
    exact hr s hs
  have hres :=
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yi_theorem1_main
      (hG1 := hG₁') (hG2 := hG₂') (hR := hR)
      (toExtSimple hG₁' hR hU₁) (toExtSimple hG₂' hR hU₂) rfl hMc hMU
      (toExtConvex hG₁' hR hM₁) (toExtConvex hG₂' hR hM₂)
      hg₁ hg₂ hΩc hS hcovI hh hh0 hhL hφ0 h00 hnorm hbd' hin1' hin2' hII'
      hν1 hν2 hcon1 hcon2 hν1in hν2in hMray'
  set F0 := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiF hG₁' hG₂' hR U φ0
    (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiN h (φ0 0))
  set Fext := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiExtend M F0
  have hFext_eq : ∀ x ∈ interior M, Fext x = F0 x := fun x hx => by
    simp only [Fext, MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.yiExtend, hx, ↓reduceIte]
  refine ⟨Fext, ?_, ?_, ?_, ?_, hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩
  · intro x hx p hp
    rw [hFext_eq x hx, metricPolarCalibEps_eq hG₂' hR U, metricPolarCalibEps_eq hG₁' hR U]
    exact hres.1 x hx p hp
  · intro x hx α
    have hev : Fext =ᶠ[𝓝 x] F0 :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx) hFext_eq
    rw [hFext_eq x hx, hev.fderiv_eq]
    exact hres.2.1 x hx α
  · intro x hx x' hx' hne
    rw [hFext_eq x hx, hFext_eq x' hx', metricPolarCalibEps_eq hG₂' hR U, metricPolarCalibEps_eq hG₁' hR U]
    exact hres.2.2.1 x hx x' hx' hne
  · rw [Set.image_congr hFext_eq]
    exact hres.2.2.2.1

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
  have hGf := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.isCometric_flat 3
  have hGtw := MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiTwistBall.isCometric_tw
  have hflat : flatCometric 3 = MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.flatCometric 3 := rfl
  have hfr : frontier (closedBall (0 : Ed 3) 1) = sphere (0 : Ed 3) 1 :=
    frontier_closedBall 0 one_ne_zero
  refine ⟨MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiTwistBall.twCometric,
    MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiTwistBall.twCometric_ne_flat,
    ⟨hGf.smooth, hGf.symm, hGf.pos⟩, ⟨hGtw.smooth, hGtw.symm, hGtw.pos⟩,
    fromExtSimple hGf two_pos MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiFlatBall.isMetricSimpleOn_flat,
    fromExtSimple hGtw two_pos MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiTwistBall.isMetricSimpleOn_tw,
    fromExtConvex hGf two_pos MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiFlatBall.isMetricConvexIn_flat,
    fromExtConvex hGtw two_pos MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiTwistBall.isMetricConvexIn_tw,
    ?_, ?_, ?_⟩
  · rw [hfr]
    exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiFlatBall.isImmersedChartCovered_sphere
  · intro p hp x hx hne
    rw [hfr] at hp
    refine ⟨?_, ?_⟩
    · rw [hflat, metricInitCovectorEps_eq hGf two_pos (ball 0 (3 / 2)) p x]
      exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiFlatBall.hin_flat hp hx hne
    · rw [metricInitCovectorEps_eq hGtw two_pos (ball 0 (3 / 2)) p x]
      exact MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiTwistBall.hin_tw hp hx hne
  · intro φ V hφ
    rw [hfr] at hφ
    rw [hflat]
    exact (yiCondII_iff hGf hGtw two_pos (ball 0 (3 / 2)) (closedBall 0 1) φ V).mpr
      (MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.YiTwistBall.yiCondII_tw hφ)

end YiBoundaryRigidity3DChallenge
end
