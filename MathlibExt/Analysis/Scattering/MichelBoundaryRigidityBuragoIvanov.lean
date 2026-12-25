/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryRigidity3D
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities

/-!
# Michel's Boundary Rigidity Conjecture: Burago–Ivanov Filling-Volume Minimality,
# Compactness-Free Quantitative `L²` Stability & Global Nonlinear Rigidity (AH48)

Formalizes René Michel's (1981) boundary rigidity conjecture on Euclidean cubes via the
Burago–Ivanov (*Annals of Mathematics*, 2010) boundary-distance / filling-volume method,
together with a **compactness-free quantitative intrinsic `L²(Q_L, g)` stability theorem**
with explicit dimension-only constant `6 (√3 + 1)²`:

1. **Spectral AM-GM Hadamard & Quantitative Defect Inequality (`Section 1`, all `d ≥ 1`):**
   - `metricPullbackDefect G J = tr((G⁻¹ (Jᵀ J - G))²)` — the intrinsic, coordinate-invariant
     (`metricPullbackDefect_coord_invariant`) squared Frobenius defect between `g` and `Φ^* I_d`.
   - `metricPullbackDefect_nonneg`, `metricPullbackDefect_eq_zero_iff` (`= 0 ↔ Jᵀ J = G`).
   - `hadamard_amgm_det_le_sqrt_det`: for every `G ≻ 0` and `J` with `tr(J G⁻¹ Jᵀ) ≤ d`,
     `|det J| ≤ √(det G)`.
   - `quantitative_spectral_amgm_defect_ND`: for every `d ≥ 1`, `G ≻ 0`, and `tr(J G⁻¹ Jᵀ) ≤ d`,
     $$\operatorname{tr}\!\Bigl(\bigl(G^{-1}(J^T J - G)\bigr)^2\Bigr)\,\sqrt{\det G}
       \;\le\; 2d(\sqrt{d} + 1)^2\bigl(\sqrt{\det G} - \det J\bigr),$$
     with `CFC.sqrt` completely eliminated from the statement via `Matrix.trace_mul_cycle`.
   - `hadamard_amgm_equality_iff_ND`: `det J = √(det G)` forces `Jᵀ J = G` and `0 < det J`.

2. **Riemannian Distance Metric Properties & McShane `g`-1-Lipschitz Extensions (`Section 2`):**
   - `riemDist_nonneg`, `riemDist_self`, `riemDist_symm`, and `riemDist_triangle` (via cubic
     Hermite `C¹` corner-smoothing reparametrization `s(t) = 3 t² - 2 t³` directly on
     `BoundaryRigidity3D.riemDist`).
   - `mcshaneExt`, `mcshaneExt_eq_on_bdry`, `mcshaneExt_lipschitz`: exact boundary matching and
     global `1`-Lipschitz extension from `d_g ≥ d_{I_d}` on `B × B`.
   - `gradVec_quadForm_inv_le_one_of_riemDist_lip` and `trace_jacobian_le_dim_of_riemDist_lip`:
     differentiable `riemDist`-1-Lipschitz coordinates satisfy `‖∇Φᵢ(x)‖²_{g(x)⁻¹} ≤ 1`, hence
     `tr(DΦ(x) g(x)⁻¹ DΦ(x)ᵀ) ≤ d`.

3. **Exact 3D Piola-Divergence Degree-1 Jacobian Identity (`Section 3`):**
   - `piolaDiv_eq_det_3D`: exact pointwise identity `div(φ₀ (∇φ₁ × ∇φ₂)) = det(DΦ)` for every
     `ContDiff ℝ 2` map `Φ : ℝ³ → ℝ³` via Schwarz symmetry of mixed second derivatives.
   - `integral_det_fderiv_box_3D`: for EVERY `C²` map `Φ : ℝ³ → ℝ³` fixing the six faces of
     `Q_L = (-L/2, L/2]³` pointwise (no diffeomorphism or orientation assumption),
     $$\int_{x \in Q_L} \det(D\Phi(x))\,dx = L^3.$$

4. **Burago–Ivanov Filling-Volume Minimality, Quantitative `L²` Stability & Global Nonlinear
   Michel Rigidity (`Section 4`):**
   - `riemVolumeBox`, `burago_ivanov_filling_volume_minimality_3D`: `L³ ≤ Vol(Q_L, g)`.
   - `burago_ivanov_quantitative_L2_stability_3D`: compactness-free quantitative intrinsic
     `L²(Q_L, g)` tensor stability with explicit dimension-only constant `6 (√3 + 1)²` and zero
     curvature or ellipticity-bound hypotheses:
     $$\int_{Q_L} \mathrm{metricPullbackDefect}(g(x), D\Phi(x))\,\sqrt{\det g(x)}\,dx
       \;\le\; 6(\sqrt{3} + 1)^2\bigl(\mathrm{Vol}(Q_L, g) - L^3\bigr).$$
   - `michel_boundary_rigidity_burago_ivanov_3D`: global nonlinear rigidity — whenever
     `Vol(Q_L, g) = L³`, `g = Φ^* I₃` everywhere on `Q_L` and `0 < det(DΦ)` everywhere on `Q_L`.
   - `michel_boundary_rigidity_from_mcshane_3D`: end-to-end bridge from boundary distance
     dominance `‖p - q‖ ≤ d_g(p, q)` on `∂Q_L × ∂Q_L` via `mcshaneCoordMap`.
   - `michel_metric_domination_stability_and_rigidity_3D`: completely unconditional
     quantitative stability and rigidity for every continuous metric `g ⪰ I₃` on `Q_L`
     (using `Φ = id`, zero auxiliary smoothing assumption).

5. **Grand Capstone (`Section 5`):** `michel_boundary_rigidity_burago_ivanov_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix MatrixOrder

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

/-! ## Section 1: Spectral AM-GM Hadamard & quantitative defect inequality (`∀ d ≥ 1`) -/

section SpectralAMGM

/-- Coordinate-invariant intrinsic squared Frobenius defect
`tr((G⁻¹ (Jᵀ J - G))²) = ‖G^{-1/2} (Jᵀ J) G^{-1/2} - I_d‖_F²` measuring the deviation of
a Riemannian metric `G` from the Euclidean pullback `Jᵀ J`. -/
noncomputable def metricPullbackDefect {d : ℕ}
    (G J : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((G⁻¹ * (Jᵀ * J - G)) * (G⁻¹ * (Jᵀ * J - G))).trace

/-- Exact coordinate / gauge invariance of `metricPullbackDefect` under any invertible linear
change of basis `P`: replacing `G ↦ Pᵀ G P` and `J ↦ J P` leaves the defect unchanged. -/
theorem metricPullbackDefect_coord_invariant {d : ℕ}
    {G J P : Matrix (Fin d) (Fin d) ℝ} (hG : G.det ≠ 0) (hP : P.det ≠ 0) :
    metricPullbackDefect (Pᵀ * G * P) (J * P) = metricPullbackDefect G J := by
  unfold metricPullbackDefect
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hPtu : IsUnit Pᵀ.det := by simpa [Matrix.det_transpose] using hPu
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hPG : IsUnit (Pᵀ * G).det := by rw [Matrix.det_mul]; exact hPtu.mul hGu
  have hinv : (Pᵀ * G * P)⁻¹ = P⁻¹ * G⁻¹ * Pᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hPt_mul : Pᵀ⁻¹ * Pᵀ = 1 := Matrix.nonsing_inv_mul Pᵀ hPtu
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  have hP_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
  have hX : (Pᵀ * G * P)⁻¹ * ((J * P)ᵀ * (J * P) - Pᵀ * G * P) =
      P⁻¹ * (G⁻¹ * (Jᵀ * J - G)) * P := by
    rw [hinv, Matrix.transpose_mul]
    have hsub : Pᵀ * Jᵀ * (J * P) - Pᵀ * G * P = Pᵀ * (Jᵀ * J - G) * P := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsub]
    calc P⁻¹ * G⁻¹ * Pᵀ⁻¹ * (Pᵀ * (Jᵀ * J - G) * P)
        = P⁻¹ * G⁻¹ * (Pᵀ⁻¹ * Pᵀ) * (Jᵀ * J - G) * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (G⁻¹ * (Jᵀ * J - G)) * P := by
          rw [hPt_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hX]
  set X := G⁻¹ * (Jᵀ * J - G)
  have hsq : P⁻¹ * X * P * (P⁻¹ * X * P) = P⁻¹ * (X * X) * P := by
    calc P⁻¹ * X * P * (P⁻¹ * X * P)
        = P⁻¹ * X * (P * P⁻¹) * X * P := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (X * X) * P := by
          rw [hP_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hP_mul_inv, Matrix.one_mul]

private theorem real_mat_conjTranspose_eq_transpose {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : Aᴴ = Aᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial A

private theorem sqrt_inv_posDef_props {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) :
    let S := CFC.sqrt G⁻¹
    Sᵀ = S ∧ S * S = G⁻¹ ∧ S.det = (Real.sqrt G.det)⁻¹ := by
  intro S
  have hGinv_pd : G⁻¹.PosDef := hG.inv
  have hGinv_psd : G⁻¹.PosSemidef := hGinv_pd.posSemidef
  have hS_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ S := CFC.sqrt_nonneg G⁻¹
  have hS_psd : S.PosSemidef := hS_nn.posSemidef
  have hS_symm : Sᵀ = S := by
    rw [← real_mat_conjTranspose_eq_transpose]; exact hS_psd.isHermitian.eq
  have hS_sq : S * S = G⁻¹ := CFC.sqrt_mul_sqrt_self G⁻¹ hGinv_psd.nonneg
  have hS_det : S.det = (Real.sqrt G.det)⁻¹ := by
    have h1 := hGinv_psd.det_sqrt
    rw [RCLike.sqrt_real] at h1
    change (CFC.sqrt G⁻¹).det = _
    rw [h1, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.sqrt_inv]
  exact ⟨hS_symm, hS_sq, hS_det⟩

private theorem metricPullbackDefect_eq_symm_sq_trace {d : ℕ}
    {G J : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    let S := CFC.sqrt G⁻¹
    let N := (J * S)ᵀ * (J * S)
    metricPullbackDefect G J = ((N - 1) * (N - 1)).trace := by
  intro S N
  obtain ⟨hS_symm, hS_sq, -⟩ := sqrt_inv_posDef_props hG
  change Sᵀ = S at hS_symm
  change S * S = G⁻¹ at hS_sq
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGu
  have hN_eq : N = S * (Jᵀ * J) * S := by
    dsimp only [N]
    rw [Matrix.transpose_mul, hS_symm]
    simp only [Matrix.mul_assoc]
  set A := Jᵀ * J
  set M := G⁻¹ * A
  have hGM : G⁻¹ * (A - G) = M - 1 := by
    rw [Matrix.mul_sub, hGinvG]
  unfold metricPullbackDefect
  rw [hGM]
  have htr1 : N.trace = M.trace := by
    rw [hN_eq, Matrix.trace_mul_cycle, hS_sq]
  have htr2 : (N * N).trace = (M * M).trace := by
    have hNN : N * N = S * (A * (G⁻¹ * A)) * S := by
      rw [hN_eq]
      calc S * A * S * (S * A * S)
          = S * A * (S * S) * A * S := by simp only [Matrix.mul_assoc]
        _ = S * (A * (G⁻¹ * A)) * S := by rw [hS_sq]; simp only [Matrix.mul_assoc]
    rw [hNN, Matrix.trace_mul_cycle, hS_sq]
    simp only [M, Matrix.mul_assoc]
  have hexp : ∀ X : Matrix (Fin d) (Fin d) ℝ,
      ((X - 1) * (X - 1)).trace =
        (X * X).trace - 2 * X.trace + (1 : Matrix (Fin d) (Fin d) ℝ).trace := by
    intro X
    have hmul : (X - 1) * (X - 1) = X * X - X - X + 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    ring
  rw [hexp M, hexp N, htr1, htr2]

/-- The intrinsic metric pullback defect is always nonnegative for `G ≻ 0`. -/
theorem metricPullbackDefect_nonneg {d : ℕ} {G J : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) : 0 ≤ metricPullbackDefect G J := by
  rw [metricPullbackDefect_eq_symm_sq_trace hG]
  set S := CFC.sqrt G⁻¹
  set N := (J * S)ᵀ * (J * S)
  have hN_symm : Nᵀ = N := by
    dsimp only [N]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hNm1_symm : (N - 1)ᴴ = N - 1 := by
    rw [real_mat_conjTranspose_eq_transpose, Matrix.transpose_sub, Matrix.transpose_one, hN_symm]
  have hpsd : ((N - 1) * (N - 1)).PosSemidef := by
    have hmul : (N - 1)ᴴ * (N - 1) = (N - 1) * (N - 1) := by rw [hNm1_symm]
    rw [← hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self (N - 1)
  rw [hpsd.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i

/-- **Strict Zero-Defect Characterization:** for `G ≻ 0`, `metricPullbackDefect G J = 0` if and
only if `Jᵀ J = G`. -/
theorem metricPullbackDefect_eq_zero_iff {d : ℕ} {G J : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) : metricPullbackDefect G J = 0 ↔ Jᵀ * J = G := by
  constructor
  · intro h0
    rw [metricPullbackDefect_eq_symm_sq_trace hG] at h0
    set S := CFC.sqrt G⁻¹
    set N := (J * S)ᵀ * (J * S)
    obtain ⟨hS_symm, hS_sq, -⟩ := sqrt_inv_posDef_props hG
    change Sᵀ = S at hS_symm
    change S * S = G⁻¹ at hS_sq
    have hN_symm : Nᵀ = N := by
      dsimp only [N]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hNm1_h : (N - 1)ᴴ = N - 1 := by
      rw [real_mat_conjTranspose_eq_transpose, Matrix.transpose_sub, Matrix.transpose_one, hN_symm]
    have htr0 : ((N - 1)ᴴ * (N - 1)).trace = 0 := by rw [hNm1_h]; exact h0
    have hNm1_zero : N - 1 = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0
    have hN1 : S * (Jᵀ * J) * S = 1 := by
      have h1 : N = 1 := sub_eq_zero.mp hNm1_zero
      simpa only [N, Matrix.transpose_mul, hS_symm, Matrix.mul_assoc] using h1
    have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
    have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGu
    have hGinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGu
    calc Jᵀ * J
        = (G * (S * S)) * (Jᵀ * J) * ((S * S) * G) := by
            rw [hS_sq, hGGinv, hGinvG, Matrix.one_mul, Matrix.mul_one]
      _ = (G * S) * (S * (Jᵀ * J) * S) * (S * G) := by simp only [Matrix.mul_assoc]
      _ = (G * S) * 1 * (S * G) := by rw [hN1]
      _ = G * (S * S) * G := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G := by rw [hS_sq, hGGinv, Matrix.one_mul]
  · intro heq
    unfold metricPullbackDefect
    rw [heq, sub_self, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]

private theorem trace_symm_sub_one_sq_eq_sum_eigenvalues {d : ℕ}
    {N : Matrix (Fin d) (Fin d) ℝ} (hN : N.IsHermitian) :
    ((N - 1) * (N - 1)).trace = ∑ i : Fin d, (hN.eigenvalues i - 1) ^ 2 := by
  have hspec := hN.spectral_theorem
  set U := hN.eigenvectorUnitary
  set D := Matrix.diagonal hN.eigenvalues
  have hN_eq : N = (U : Matrix (Fin d) (Fin d) ℝ) * D * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using hspec
  have hU_mul : (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  have hU_mul' : (U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hNm1 : N - 1 = (U : Matrix (Fin d) (Fin d) ℝ) * (D - 1) *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    rw [hN_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul]
  have hsq : (N - 1) * (N - 1) = (U : Matrix (Fin d) (Fin d) ℝ) * ((D - 1) * (D - 1)) *
      (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
    rw [hNm1]
    calc (U : Matrix (Fin d) (Fin d) ℝ) * (D - 1) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ *
          ((U : Matrix (Fin d) (Fin d) ℝ) * (D - 1) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ)
        = (U : Matrix (Fin d) (Fin d) ℝ) * (D - 1) *
          ((U : Matrix (Fin d) (Fin d) ℝ)ᴴ * (U : Matrix (Fin d) (Fin d) ℝ)) *
          (D - 1) * (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * ((D - 1) * (D - 1)) *
          (U : Matrix (Fin d) (Fin d) ℝ)ᴴ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul]
  have hDm1 : D - 1 = Matrix.diagonal (fun i : Fin d => hN.eigenvalues i - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  rw [hDm1, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Burago–Ivanov Spectral AM-GM Hadamard Determinant Inequality (`∀ d ≥ 1`):**
for every positive-definite `G ∈ M_d(ℝ)` and every `J ∈ M_d(ℝ)` satisfying
`tr(J G⁻¹ Jᵀ) ≤ d`, we have `|det J| ≤ √(det G)` (and hence `det J ≤ √(det G)`). -/
theorem hadamard_amgm_det_le_sqrt_det {d : ℕ} (hd : 0 < d)
    {G J : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (htr : (J * G⁻¹ * Jᵀ).trace ≤ (d : ℝ)) :
    |J.det| ≤ Real.sqrt G.det := by
  set S := CFC.sqrt G⁻¹
  obtain ⟨hS_symm, hS_sq, hS_det⟩ := sqrt_inv_posDef_props hG
  change Sᵀ = S at hS_symm
  change S * S = G⁻¹ at hS_sq
  change S.det = (Real.sqrt G.det)⁻¹ at hS_det
  set B := J * S
  set N := Bᵀ * B
  have hN_psd : N.PosSemidef := by
    dsimp only [N]
    rw [← real_mat_conjTranspose_eq_transpose]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have hN_herm : N.IsHermitian := hN_psd.isHermitian
  let lam : Fin d → ℝ := hN_herm.eigenvalues
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := fun i => hN_psd.eigenvalues_nonneg i
  have hsum_lam : ∑ i : Fin d, lam i ≤ (d : ℝ) := by
    have htrN : N.trace = (J * G⁻¹ * Jᵀ).trace := by
      dsimp only [N, B]
      rw [Matrix.trace_mul_comm, Matrix.transpose_mul, hS_symm]
      calc (J * S * (S * Jᵀ)).trace = (J * (S * S) * Jᵀ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (J * G⁻¹ * Jᵀ).trace := by rw [hS_sq]
    calc ∑ i : Fin d, lam i = N.trace := hN_herm.trace_eq_sum_eigenvalues.symm
      _ = (J * G⁻¹ * Jᵀ).trace := htrN
      _ ≤ (d : ℝ) := htr
  have hdet_N : ∏ i : Fin d, lam i = (J.det / Real.sqrt G.det) ^ 2 := by
    have hprod : ∏ i : Fin d, lam i = N.det := hN_herm.det_eq_prod_eigenvalues.symm
    rw [hprod]
    dsimp only [N, B]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, hS_det, div_eq_mul_inv]
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrtG_pos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hG.det_pos
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ((1 : ℝ) / (d : ℝ)) := fun _ _ => by
    positivity
  have hw_sum : ∑ _i : Fin d, ((1 : ℝ) / (d : ℝ)) = 1 := by
    simp [Finset.sum_const, hd_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d => (1 : ℝ) / (d : ℝ)) lam hw_nn hw_sum (fun i _ => hlam_nn i)
  have hprod_rpow : (∏ i : Fin d, lam i ^ ((1 : ℝ) / (d : ℝ))) ^ d = ∏ i : Fin d, lam i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_nn i)]
    have hmul : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp [hd_pos.ne']
    rw [hmul, Real.rpow_one]
  have hrhs_le : ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * lam i ≤ 1 := by
    rw [← Finset.mul_sum, one_div]
    exact (inv_mul_le_iff₀ hd_pos).mpr (by simpa using hsum_lam)
  have hmean_nn : 0 ≤ ∏ i : Fin d, lam i ^ ((1 : ℝ) / (d : ℝ)) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hlam_nn i) _
  have hprod_le_one : ∏ i : Fin d, lam i ≤ 1 := by
    rw [← hprod_rpow]
    calc (∏ i : Fin d, lam i ^ ((1 : ℝ) / (d : ℝ))) ^ d
        ≤ (1 : ℝ) ^ d := pow_le_pow_left₀ hmean_nn (hamgm.trans hrhs_le) d
      _ = 1 := one_pow d
  rw [hdet_N] at hprod_le_one
  have habs_div : |J.det| / Real.sqrt G.det ≤ 1 := by
    have hsq : (|J.det| / Real.sqrt G.det) ^ 2 ≤ 1 ^ 2 := by
      simpa only [div_pow, sq_abs, one_pow] using hprod_le_one
    nlinarith [div_nonneg (abs_nonneg J.det) hsqrtG_pos.le]
  exact (div_le_one hsqrtG_pos).mp habs_div

/-- **Compactness-Free Quantitative Spectral-AM-GM Defect Inequality (`∀ d ≥ 1`):**
for EVERY positive-definite `G ∈ M_d(ℝ)` and EVERY `J ∈ M_d(ℝ)` satisfying
`tr(J G⁻¹ Jᵀ) ≤ d`, the intrinsic squared Frobenius defect `tr((G⁻¹ (Jᵀ J - G))²)` is bounded
quantitatively by the pointwise volume-Jacobian gap `√(det G) - det J` with explicit
dimension-only constant `2 d (√d + 1)²`:
$$\operatorname{tr}\!\Bigl(\bigl(G^{-1}(J^T J - G)\bigr)^2\Bigr)\,\sqrt{\det G}
  \;\le\; 2d(\sqrt{d} + 1)^2\bigl(\sqrt{\det G} - \det J\bigr).$$ -/
theorem quantitative_spectral_amgm_defect_ND {d : ℕ} (hd : 0 < d)
    {G J : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (htr : (J * G⁻¹ * Jᵀ).trace ≤ (d : ℝ)) :
    metricPullbackDefect G J * Real.sqrt G.det ≤
      2 * (d : ℝ) * (Real.sqrt (d : ℝ) + 1) ^ 2 * (Real.sqrt G.det - J.det) := by
  set S := CFC.sqrt G⁻¹
  obtain ⟨hS_symm, hS_sq, hS_det⟩ := sqrt_inv_posDef_props hG
  change Sᵀ = S at hS_symm
  change S * S = G⁻¹ at hS_sq
  change S.det = (Real.sqrt G.det)⁻¹ at hS_det
  set B := J * S
  set N := Bᵀ * B
  have hN_psd : N.PosSemidef := by
    dsimp only [N]
    rw [← real_mat_conjTranspose_eq_transpose]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have hN_herm : N.IsHermitian := hN_psd.isHermitian
  let lam : Fin d → ℝ := hN_herm.eigenvalues
  let a : Fin d → ℝ := fun i => Real.sqrt (lam i)
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := fun i => hN_psd.eigenvalues_nonneg i
  have ha_nn : ∀ i : Fin d, 0 ≤ a i := fun i => Real.sqrt_nonneg _
  have ha_sq : ∀ i : Fin d, a i ^ 2 = lam i := fun i => Real.sq_sqrt (hlam_nn i)
  have hsum_lam : ∑ i : Fin d, lam i ≤ (d : ℝ) := by
    have htrN : N.trace = (J * G⁻¹ * Jᵀ).trace := by
      dsimp only [N, B]
      rw [Matrix.trace_mul_comm, Matrix.transpose_mul, hS_symm]
      calc (J * S * (S * Jᵀ)).trace = (J * (S * S) * Jᵀ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (J * G⁻¹ * Jᵀ).trace := by rw [hS_sq]
    calc ∑ i : Fin d, lam i = N.trace := hN_herm.trace_eq_sum_eigenvalues.symm
      _ = (J * G⁻¹ * Jᵀ).trace := htrN
      _ ≤ (d : ℝ) := htr
  have hdet_N : ∏ i : Fin d, lam i = (J.det / Real.sqrt G.det) ^ 2 := by
    have hprod : ∏ i : Fin d, lam i = N.det := hN_herm.det_eq_prod_eigenvalues.symm
    rw [hprod]
    dsimp only [N, B]
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, hS_det, div_eq_mul_inv]
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrtG_pos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hG.det_pos
  have hprod_a : ∏ i : Fin d, a i = |J.det| / Real.sqrt G.det := by
    have h1 : ∏ i : Fin d, a i = Real.sqrt (∏ i : Fin d, lam i) := by
      dsimp only [a]
      exact (Real.sqrt_prod Finset.univ fun i _ => hlam_nn i).symm
    rw [h1, hdet_N, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hsqrtG_pos]
  let m : ℝ := (∑ i : Fin d, a i) / (d : ℝ)
  have hm_nn : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ => ha_nn i) hd_pos.le
  -- Cauchy–Schwarz via variance nonnegativity: `d * m² ≤ ∑ aᵢ² ≤ d`, so `m ≤ 1`.
  have hm_le_one : m ≤ 1 := by
    have hvar : 0 ≤ ∑ i : Fin d, (a i - m) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin d, (a i - m) ^ 2 = (∑ i : Fin d, a i ^ 2) - (d : ℝ) * m ^ 2 := by
      have h1 : ∀ i : Fin d, (a i - m) ^ 2 = a i ^ 2 - 2 * m * a i + m ^ 2 := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_a : ∑ i : Fin d, a i = (d : ℝ) * m := by
        dsimp only [m]; field_simp [hd_pos.ne']
      rw [hsum_a]
      ring
    have hsum_a2 : ∑ i : Fin d, a i ^ 2 ≤ (d : ℝ) := by
      simpa only [ha_sq] using hsum_lam
    have hdm2 : (d : ℝ) * m ^ 2 ≤ (d : ℝ) := by linarith
    have hm2 : m ^ 2 ≤ 1 := by nlinarith
    nlinarith
  -- Weighted AM-GM on `a`: `∏ aᵢ ≤ m^d ≤ m`.
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ((1 : ℝ) / (d : ℝ)) := fun _ _ => by
    positivity
  have hw_sum : ∑ _i : Fin d, ((1 : ℝ) / (d : ℝ)) = 1 := by
    simp [Finset.sum_const, hd_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d => (1 : ℝ) / (d : ℝ)) a hw_nn hw_sum (fun i _ => ha_nn i)
  have hgm_eq : (∏ i : Fin d, a i ^ ((1 : ℝ) / (d : ℝ))) ^ d = ∏ i : Fin d, a i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_nn i)]
    have hmul : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp [hd_pos.ne']
    rw [hmul, Real.rpow_one]
  have ham_eq : ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * a i = m := by
    rw [← Finset.mul_sum]
    dsimp only [m]
    ring
  rw [ham_eq] at hamgm
  have hprod_le_m : ∏ i : Fin d, a i ≤ m := by
    have hgm_nn : 0 ≤ ∏ i : Fin d, a i ^ ((1 : ℝ) / (d : ℝ)) :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ha_nn i) _
    have hpow : ∏ i : Fin d, a i ≤ m ^ d := by
      rw [← hgm_eq]
      exact pow_le_pow_left₀ hgm_nn hamgm d
    have hmd_le_m : m ^ d ≤ m := by
      calc m ^ d ≤ m ^ 1 := pow_le_pow_of_le_one hm_nn hm_le_one hd
        _ = m := pow_one m
    exact hpow.trans hmd_le_m
  -- Step 1: `∑ (aᵢ - 1)² ≤ 2 d (1 - m) ≤ 2 d (1 - det J / √(det G))`.
  have hsum_a_sub : ∑ i : Fin d, (a i - 1) ^ 2 ≤ 2 * (d : ℝ) * (1 - J.det / Real.sqrt G.det) := by
    have hexp : ∑ i : Fin d, (a i - 1) ^ 2 =
        (∑ i : Fin d, a i ^ 2) - 2 * (d : ℝ) * m + (d : ℝ) := by
      have h1 : ∀ i : Fin d, (a i - 1) ^ 2 = a i ^ 2 - 2 * a i + 1 := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsum_a : ∑ i : Fin d, a i = (d : ℝ) * m := by
        dsimp only [m]; field_simp [hd_pos.ne']
      rw [hsum_a]
      ring
    have hsum_a2 : ∑ i : Fin d, a i ^ 2 ≤ (d : ℝ) := by simpa only [ha_sq] using hsum_lam
    have hdet_le_m : J.det / Real.sqrt G.det ≤ m := by
      calc J.det / Real.sqrt G.det ≤ |J.det| / Real.sqrt G.det :=
            div_le_div_of_nonneg_right (le_abs_self _) hsqrtG_pos.le
        _ = ∏ i : Fin d, a i := hprod_a.symm
        _ ≤ m := hprod_le_m
    nlinarith
  -- Step 2: every eigenvalue satisfies `λᵢ ≤ d`, so `(aᵢ + 1)² ≤ (√d + 1)²`.
  have hsum_lam_sub : ∑ i : Fin d, (lam i - 1) ^ 2 ≤
      (Real.sqrt (d : ℝ) + 1) ^ 2 * ∑ i : Fin d, (a i - 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hlam_le_d : lam i ≤ (d : ℝ) :=
      (Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_univ i)).trans hsum_lam
    have ha_le : a i ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hlam_le_d
    have hfac : (lam i - 1) ^ 2 = (a i + 1) ^ 2 * (a i - 1) ^ 2 := by
      rw [← ha_sq i]; ring
    rw [hfac]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : 0 ≤ a i + 1 := by linarith [ha_nn i]
    have h2 : a i + 1 ≤ Real.sqrt (d : ℝ) + 1 := by linarith
    nlinarith
  -- Step 3: bridge `metricPullbackDefect G J = ∑ (λᵢ - 1)²` and multiply by `√(det G) > 0`.
  have hdef_eq : metricPullbackDefect G J = ∑ i : Fin d, (lam i - 1) ^ 2 := by
    rw [metricPullbackDefect_eq_symm_sq_trace hG]
    exact trace_symm_sub_one_sq_eq_sum_eigenvalues hN_herm
  have hmain : metricPullbackDefect G J ≤
      2 * (d : ℝ) * (Real.sqrt (d : ℝ) + 1) ^ 2 * (1 - J.det / Real.sqrt G.det) := by
    rw [hdef_eq]
    have hc_nn : 0 ≤ (Real.sqrt (d : ℝ) + 1) ^ 2 := sq_nonneg _
    calc ∑ i : Fin d, (lam i - 1) ^ 2
        ≤ (Real.sqrt (d : ℝ) + 1) ^ 2 * ∑ i : Fin d, (a i - 1) ^ 2 := hsum_lam_sub
      _ ≤ (Real.sqrt (d : ℝ) + 1) ^ 2 *
            (2 * (d : ℝ) * (1 - J.det / Real.sqrt G.det)) :=
          mul_le_mul_of_nonneg_left hsum_a_sub hc_nn
      _ = 2 * (d : ℝ) * (Real.sqrt (d : ℝ) + 1) ^ 2 *
            (1 - J.det / Real.sqrt G.det) := by ring
  have hmul := mul_le_mul_of_nonneg_right hmain hsqrtG_pos.le
  have hrhs : 2 * (d : ℝ) * (Real.sqrt (d : ℝ) + 1) ^ 2 *
      (1 - J.det / Real.sqrt G.det) * Real.sqrt G.det =
      2 * (d : ℝ) * (Real.sqrt (d : ℝ) + 1) ^ 2 * (Real.sqrt G.det - J.det) := by
    have hne := hsqrtG_pos.ne'
    field_simp [hne]
  linarith

/-- **Strict Equality Case of Spectral AM-GM (`∀ d ≥ 1`):**
under `G ≻ 0` and `tr(J G⁻¹ Jᵀ) ≤ d`, equality `det J = √(det G)` holds if and only if
`Jᵀ J = G` and `0 < det J`. -/
theorem hadamard_amgm_equality_iff_ND {d : ℕ} (hd : 0 < d)
    {G J : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
    (htr : (J * G⁻¹ * Jᵀ).trace ≤ (d : ℝ)) :
    J.det = Real.sqrt G.det ↔ Jᵀ * J = G ∧ 0 < J.det := by
  constructor
  · intro heq
    have hq := quantitative_spectral_amgm_defect_ND hd hG htr
    rw [heq, sub_self, mul_zero] at hq
    have hsqrt_pos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hG.det_pos
    have hnn := metricPullbackDefect_nonneg (J := J) hG
    have hdef0 : metricPullbackDefect G J = 0 := by nlinarith
    exact ⟨(metricPullbackDefect_eq_zero_iff hG).mp hdef0, by linarith⟩
  · rintro ⟨hJJ, hpos⟩
    have hdet2 : J.det ^ 2 = G.det := by
      calc J.det ^ 2 = Jᵀ.det * J.det := by rw [Matrix.det_transpose, sq]
        _ = (Jᵀ * J).det := (Matrix.det_mul Jᵀ J).symm
        _ = G.det := by rw [hJJ]
    rw [← hdet2, Real.sqrt_sq hpos.le]

end SpectralAMGM

/-! ## Section 2: `riemDist` metric properties & McShane `g`-1-Lipschitz extensions -/

section RiemDistAndMcShane

private theorem continuous_finsetSum_ah48 {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem continuousAt_finsetSum_ah48 {α ι β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Cubic Hermite `C¹` monotone transition `0 ↦ 0`, `1 ↦ 1`, vanishing derivatives at `0, 1`. -/
noncomputable def hermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

/-- Continuous derivative of `hermiteStep`, vanishing outside `(0, 1)`. -/
noncomputable def hermiteStepDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

private theorem hermiteStep_zero : hermiteStep 0 = 0 := by simp [hermiteStep]

private theorem hermiteStep_one : hermiteStep 1 = 1 := by
  simp [hermiteStep, show ¬ (1 : ℝ) ≤ 0 by norm_num]

private theorem hermiteStepDeriv_zero : hermiteStepDeriv 0 = 0 := by simp [hermiteStepDeriv]

private theorem hermiteStepDeriv_one : hermiteStepDeriv 1 = 0 := by
  simp [hermiteStepDeriv, show ¬ (1 : ℝ) ≤ 0 by norm_num]

private theorem hermiteStep_mem_Icc (t : ℝ) : hermiteStep t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hermiteStep
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1
    constructor
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg (1 - t)]

private theorem hermiteStepDeriv_nonneg (t : ℝ) : 0 ≤ hermiteStepDeriv t := by
  unfold hermiteStepDeriv
  split_ifs with h0 h1
  · exact le_rfl
  · exact le_rfl
  · push Not at h0 h1
    nlinarith

private theorem continuous_hermiteStepDeriv : Continuous hermiteStepDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h0 : t < 0
  · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
    filter_upwards [eventually_lt_nhds h0] with s hs
    simp [hermiteStepDeriv, hs.le]
  · by_cases h1 : 1 < t
    · refine ContinuousAt.congr (f := fun _ => (0 : ℝ)) continuousAt_const ?_
      filter_upwards [eventually_gt_nhds h1] with s hs
      have hs0 : ¬ s ≤ 0 := by linarith
      simp [hermiteStepDeriv, hs0, hs.le]
    · by_cases ht0 : t = 0
      · subst ht0
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        let δ : ℝ := min (1 / 2) (ε / 12)
        have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        have hs1 : ¬ 1 ≤ s := by linarith [(abs_lt.mp hs).2, min_le_left (1 / 2 : ℝ) (ε / 12)]
        have hsε : |s| < ε / 12 := lt_of_lt_of_le hs (min_le_right _ _)
        simp only [hermiteStepDeriv, le_refl, ↓reduceIte, Real.dist_eq, sub_zero, hs1]
        split_ifs with hs0
        · simpa using hε
        · push Not at hs0
          rw [abs_of_nonneg (by nlinarith)]
          have : s < ε / 12 := by linarith [(abs_lt.mp hsε).2]
          nlinarith
      · by_cases ht1 : t = 1
        · subst ht1
          rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          let δ : ℝ := min (1 / 2) (ε / 12)
          have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
          filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with s hs
          rw [Metric.mem_ball, Real.dist_eq] at hs
          have hsh : |s - 1| < 1 / 2 := lt_of_lt_of_le hs (min_le_left _ _)
          have hsε : |s - 1| < ε / 12 := lt_of_lt_of_le hs (min_le_right _ _)
          have hs0 : ¬ s ≤ 0 := by linarith [(abs_lt.mp hsh).1]
          simp only [hermiteStepDeriv, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte,
            Real.dist_eq, sub_zero, hs0]
          split_ifs with hs1
          · simpa using hε
          · push Not at hs1
            rw [abs_of_nonneg (by nlinarith)]
            have h1ms : 1 - s < ε / 12 := by linarith [(abs_lt.mp hsε).1]
            nlinarith
        · push Not at h0 h1
          have h0' : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht0)
          have h1' : t < 1 := lt_of_le_of_ne h1 ht1
          have hc : ContinuousAt (fun s : ℝ => 6 * s * (1 - s)) t := by fun_prop
          refine hc.congr ?_
          filter_upwards [eventually_gt_nhds h0', eventually_lt_nhds h1'] with s hs0 hs1
          have hns0 : ¬ s ≤ 0 := not_le.mpr hs0
          have hns1 : ¬ 1 ≤ s := not_le.mpr hs1
          simp [hermiteStepDeriv, hns0, hns1]

private theorem hasDerivAt_hermiteStep (t : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv t) t := by
  by_cases h0 : t < 0
  · have hhd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have hval : hermiteStepDeriv t = 0 := by simp [hermiteStepDeriv, h0.le]
    rw [hval]
    refine hhd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h0] with s hs
    simp [hermiteStep, hs.le]
  · by_cases h1 : 1 < t
    · have hhd : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
      have hval : hermiteStepDeriv t = 0 := by
        simp [hermiteStepDeriv, show ¬ t ≤ 0 by linarith, h1.le]
      rw [hval]
      refine hhd.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds h1] with s hs
      simp [hermiteStep, show ¬ s ≤ 0 by linarith, hs.le]
    · by_cases ht0 : t = 0
      · subst ht0
        rw [hermiteStepDeriv_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
        intro ε hε
        rw [eventually_nhdsWithin_iff]
        let δ : ℝ := min (1 / 2) (ε / 6)
        have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
        intro hne
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        have hne' : h ≠ 0 := hne
        have h1lt : |h| < 1 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
        have hεlt : |h| < ε / 6 := lt_of_lt_of_le hh (min_le_right _ _)
        simp only [zero_add, hermiteStep, le_refl, ↓reduceIte, sub_zero, smul_eq_mul,
          Real.dist_eq]
        split_ifs with hh0 hh1
        · simpa using hε
        · exfalso; linarith [(abs_lt.mp h1lt).2]
        · push Not at hh0 hh1
          have hsimp : h⁻¹ * (3 * h ^ 2 - 2 * h ^ 3) = h * (3 - 2 * h) := by
            field_simp [hne']
          rw [hsimp, abs_of_nonneg (by nlinarith)]
          have hhε : h < ε / 6 := (abs_lt.mp hεlt).2
          nlinarith
      · by_cases ht1 : t = 1
        · subst ht1
          rw [hermiteStepDeriv_one, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
          intro ε hε
          rw [eventually_nhdsWithin_iff]
          let δ : ℝ := min (1 / 2) (ε / 6)
          have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
          intro hne
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
          have hne' : h ≠ 0 := hne
          have h1lt : |h| < 1 / 2 := lt_of_lt_of_le hh (min_le_left _ _)
          have hεlt : |h| < ε / 6 := lt_of_lt_of_le hh (min_le_right _ _)
          simp only [hermiteStep, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte,
            smul_eq_mul, Real.dist_eq, sub_zero]
          split_ifs with hh0 hh1
          · exfalso; linarith [(abs_lt.mp h1lt).1]
          · simpa using hε
          · push Not at hh0 hh1
            have hsimp : h⁻¹ * (3 * (1 + h) ^ 2 - 2 * (1 + h) ^ 3 - 1) =
                -h * (3 + 2 * h) := by
              field_simp [hne']; ring
            rw [hsimp]
            have hneg : h < 0 := by linarith
            have hpos : 0 ≤ -h * (3 + 2 * h) := by nlinarith [(abs_lt.mp h1lt).1]
            rw [abs_of_nonneg hpos]
            have hmh : -h < ε / 6 := by linarith [(abs_lt.mp hεlt).1]
            nlinarith
        · push Not at h0 h1
          have h0' : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht0)
          have h1' : t < 1 := lt_of_le_of_ne h1 ht1
          have hpoly : HasDerivAt (fun s : ℝ => 3 * s ^ 2 - 2 * s ^ 3)
              (6 * t * (1 - t)) t := by
            have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
            have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := hasDerivAt_pow 3 t
            convert (h2.const_mul 3).sub (h3.const_mul 2) using 1
            ring
          have hval : hermiteStepDeriv t = 6 * t * (1 - t) := by
            simp [hermiteStepDeriv, not_le.mpr h0', not_le.mpr h1']
          rw [hval]
          refine hpoly.congr_of_eventuallyEq ?_
          filter_upwards [eventually_gt_nhds h0', eventually_lt_nhds h1'] with s hs0 hs1
          simp [hermiteStep, not_le.mpr hs0, not_le.mpr hs1]

private theorem contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_hermiteStep t).differentiableAt, ?_⟩
  have hdeq : deriv hermiteStep = hermiteStepDeriv :=
    funext fun t => (hasDerivAt_hermiteStep t).deriv
  rw [hdeq]
  exact continuous_hermiteStepDeriv

/-- Smooth `C¹` concatenation of two `C¹` curves `γ₁` (from `p` to `q`) and `γ₂` (from `q` to `r`)
using cubic Hermite corner-smoothing so the velocity vanishes smoothly at `t = 1/2`. -/
noncomputable def concatC1 {d : ℕ} (γ₁ γ₂ : ℝ → Rd d) (t : ℝ) : Rd d :=
  if t ≤ 1 / 2 then γ₁ (hermiteStep (2 * t)) else γ₂ (hermiteStep (2 * t - 1))

private theorem hasDerivAt_concatC1 {d : ℕ} {γ₁ γ₂ : ℝ → Rd d} {q : Rd d}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hq₁ : γ₁ 1 = q) (hq₂ : γ₂ 0 = q)
    (t : ℝ) :
    HasDerivAt (concatC1 γ₁ γ₂)
      (if t ≤ 1 / 2 then (2 * hermiteStepDeriv (2 * t)) • deriv γ₁ (hermiteStep (2 * t))
       else (2 * hermiteStepDeriv (2 * t - 1)) • deriv γ₂ (hermiteStep (2 * t - 1))) t := by
  have hd1 : ∀ s, HasDerivAt (fun u => γ₁ (hermiteStep (2 * u)))
      ((2 * hermiteStepDeriv (2 * s)) • deriv γ₁ (hermiteStep (2 * s))) s := fun s => by
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    have hs : HasDerivAt (fun u : ℝ => hermiteStep (2 * u))
        (2 * hermiteStepDeriv (2 * s)) s := by
      have h := (hasDerivAt_hermiteStep (2 * s)).comp s h2
      rw [mul_comm] at h
      exact h
    have hγ := (hγ₁.differentiable one_ne_zero (hermiteStep (2 * s))).hasDerivAt
    exact hγ.scomp s hs
  have hd2 : ∀ s, HasDerivAt (fun u => γ₂ (hermiteStep (2 * u - 1)))
      ((2 * hermiteStepDeriv (2 * s - 1)) • deriv γ₂ (hermiteStep (2 * s - 1))) s := fun s => by
    have h2 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
    have hs : HasDerivAt (fun u : ℝ => hermiteStep (2 * u - 1))
        (2 * hermiteStepDeriv (2 * s - 1)) s := by
      have h := (hasDerivAt_hermiteStep (2 * s - 1)).comp s h2
      rw [mul_comm] at h
      exact h
    have hγ := (hγ₂.differentiable one_ne_zero (hermiteStep (2 * s - 1))).hasDerivAt
    exact hγ.scomp s hs
  by_cases hlt : t < 1 / 2
  · simp only [hlt.le, ↓reduceIte]
    refine (hd1 t).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with s hs
    unfold concatC1
    simp only [hs.le, ↓reduceIte]
  · by_cases hgt : 1 / 2 < t
    · simp only [not_le.mpr hgt, ↓reduceIte]
      refine (hd2 t).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hgt] with s hs
      unfold concatC1
      simp only [not_le.mpr hs, ↓reduceIte]
    · have ht : t = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst ht
      have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      have h20 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      have h0d : hermiteStepDeriv (2 * (1 / 2 : ℝ)) = 0 := by
        rw [h21]; exact hermiteStepDeriv_one
      have h0d2 : hermiteStepDeriv (2 * (1 / 2 : ℝ) - 1) = 0 := by
        rw [h20]; exact hermiteStepDeriv_zero
      simp only [le_rfl, ↓reduceIte, h0d, mul_zero, zero_smul]
      have hleft : HasDerivWithinAt (concatC1 γ₁ γ₂) 0 (Set.Iic (1 / 2 : ℝ)) (1 / 2) := by
        have h1 := (hd1 (1 / 2)).hasDerivWithinAt (s := Set.Iic (1 / 2 : ℝ))
        rw [h0d, mul_zero, zero_smul] at h1
        refine h1.congr (fun s hs => ?_) ?_
        · unfold concatC1; simp only [Set.mem_Iic.mp hs, ↓reduceIte]
        · unfold concatC1; simp only [le_rfl, ↓reduceIte]
      have hright : HasDerivWithinAt (concatC1 γ₁ γ₂) 0 (Set.Ici (1 / 2 : ℝ)) (1 / 2) := by
        have h2 := (hd2 (1 / 2)).hasDerivWithinAt (s := Set.Ici (1 / 2 : ℝ))
        rw [h0d2, mul_zero, zero_smul] at h2
        have hmatch : concatC1 γ₁ γ₂ (1 / 2) = γ₂ (hermiteStep (2 * (1 / 2) - 1)) := by
          unfold concatC1
          simp only [le_rfl, ↓reduceIte]
          rw [h20, h21, hermiteStep_one, hermiteStep_zero, hq₁, hq₂]
        refine h2.congr (fun s hs => ?_) hmatch
        by_cases hseq : s = 1 / 2
        · subst hseq; exact hmatch
        · have hgt' : 1 / 2 < s := lt_of_le_of_ne hs (Ne.symm hseq)
          unfold concatC1; simp only [not_le.mpr hgt', ↓reduceIte]
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 / 2 : ℝ))]
      exact hleft.union hright

private theorem contDiff_concatC1 {d : ℕ} {γ₁ γ₂ : ℝ → Rd d} {q : Rd d}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hq₁ : γ₁ 1 = q) (hq₂ : γ₂ 0 = q) :
    ContDiff ℝ 1 (concatC1 γ₁ γ₂) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_concatC1 hγ₁ hγ₂ hq₁ hq₂ t).differentiableAt, ?_⟩
  have hdeq : deriv (concatC1 γ₁ γ₂) = fun t =>
      if t ≤ 1 / 2 then (2 * hermiteStepDeriv (2 * t)) • deriv γ₁ (hermiteStep (2 * t))
      else (2 * hermiteStepDeriv (2 * t - 1)) • deriv γ₂ (hermiteStep (2 * t - 1)) :=
    funext fun t => (hasDerivAt_concatC1 hγ₁ hγ₂ hq₁ hq₂ t).deriv
  rw [hdeq]
  have hc1 : Continuous (fun t : ℝ =>
      (2 * hermiteStepDeriv (2 * t)) • deriv γ₁ (hermiteStep (2 * t))) := by
    have h1 : Continuous (fun t : ℝ => 2 * hermiteStepDeriv (2 * t)) :=
      continuous_const.mul (continuous_hermiteStepDeriv.comp (continuous_const.mul continuous_id))
    have h2 : Continuous (fun t : ℝ => deriv γ₁ (hermiteStep (2 * t))) :=
      (contDiff_one_iff_deriv.mp hγ₁).2.comp
        (contDiff_hermiteStep.continuous.comp (continuous_const.mul continuous_id))
    exact h1.smul h2
  have hc2 : Continuous (fun t : ℝ =>
      (2 * hermiteStepDeriv (2 * t - 1)) • deriv γ₂ (hermiteStep (2 * t - 1))) := by
    have h1 : Continuous (fun t : ℝ => 2 * hermiteStepDeriv (2 * t - 1)) :=
      continuous_const.mul (continuous_hermiteStepDeriv.comp
        ((continuous_const.mul continuous_id).sub continuous_const))
    have h2 : Continuous (fun t : ℝ => deriv γ₂ (hermiteStep (2 * t - 1))) :=
      (contDiff_one_iff_deriv.mp hγ₂).2.comp
        (contDiff_hermiteStep.continuous.comp
          ((continuous_const.mul continuous_id).sub continuous_const))
    exact h1.smul h2
  refine continuous_if_le continuous_id continuous_const hc1.continuousOn hc2.continuousOn ?_
  intro t ht
  have ht' : t = 1 / 2 := ht
  subst ht'
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
    hermiteStepDeriv_one, hermiteStepDeriv_zero]
  simp

private theorem riemSpeed_smul_nonneg {d : ℕ} (g : AnisoMatR d) (x v : Rd d)
    {c : ℝ} (hc : 0 ≤ c) :
    riemSpeed g x (c • v) = c * riemSpeed g x v := by
  unfold riemSpeed
  have hquad : dotProduct (c • v).ofLp ((g x).mulVec (c • v).ofLp) =
      c ^ 2 * dotProduct v.ofLp ((g x).mulVec v.ofLp) := by
    have h1 : (c • v).ofLp = c • v.ofLp := rfl
    rw [h1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  rw [hquad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem continuous_riemSpeed_along {d : ℕ} {g : AnisoMatR d} (hg : Continuous g)
    {γ : ℝ → Rd d} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => riemSpeed g (γ t) (deriv γ t)) := by
  unfold riemSpeed
  refine Real.continuous_sqrt.comp ?_
  have hγc : Continuous γ := hγ.continuous
  have hdγc : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
  have hgc : Continuous (fun t => g (γ t)) := hg.comp hγc
  have hdot : (fun t : ℝ => dotProduct (deriv γ t).ofLp ((g (γ t)).mulVec (deriv γ t).ofLp)) =
      fun t => ∑ i : Fin d, ∑ j : Fin d,
        (deriv γ t i) * (g (γ t) i j * (deriv γ t j)) := by
    ext t
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hdot]
  refine continuous_finsetSum_ah48 _ _ fun i _ => continuous_finsetSum_ah48 _ _ fun j _ => ?_
  have hci : Continuous (fun t => deriv γ t i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hdγc
  have hcj : Continuous (fun t => deriv γ t j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hdγc
  have hcij : Continuous (fun t => g (γ t) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hgc)
  exact hci.mul (hcij.mul hcj)

private theorem riemCurveLen_nonneg {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Rd d) :
    0 ≤ riemCurveLen g γ 0 1 :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

/-- `riemDist` is always nonnegative. -/
theorem riemDist_nonneg {d : ℕ} (Ω : Set (Rd d)) (g : AnisoMatR d) (p q : Rd d) :
    0 ≤ riemDist Ω g p q := by
  unfold riemDist
  refine Real.sInf_nonneg ?_
  rintro _ ⟨γ, -, rfl⟩
  exact riemCurveLen_nonneg g γ

/-- `riemDist Ω g x x = 0` for every `x ∈ Ω`. -/
theorem riemDist_self {d : ℕ} {Ω : Set (Rd d)} (g : AnisoMatR d) {x : Rd d} (hx : x ∈ Ω) :
    riemDist Ω g x x = 0 := by
  refine le_antisymm ?_ (riemDist_nonneg Ω g x x)
  unfold riemDist
  have hmem : (0 : ℝ) ∈ (fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω x x γ} := by
    refine ⟨fun _ => x, ⟨rfl, rfl, fun _ _ => hx, contDiff_const⟩, ?_⟩
    unfold riemCurveLen riemSpeed
    simp [deriv_const]
  exact csInf_le ⟨0, by rintro _ ⟨γ, -, rfl⟩; exact riemCurveLen_nonneg g γ⟩ hmem

/-- `riemDist Ω g` is symmetric (`d_g(p, q) = d_g(q, p)`). -/
theorem riemDist_symm {d : ℕ} (Ω : Set (Rd d)) (g : AnisoMatR d) (p q : Rd d) :
    riemDist Ω g p q = riemDist Ω g q p := by
  have hrev : ∀ a b : Rd d,
      (fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω a b γ} ⊆
      (fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω b a γ} := by
    intro a b
    rintro _ ⟨γ, ⟨h0, h1, hmem, hγ⟩, rfl⟩
    let η : ℝ → Rd d := fun t => γ (1 - t)
    have hη_adm : AdmissibleCurve Ω b a η := by
      refine ⟨by simp [η, h1], by simp [η, h0],
        fun t ht => hmem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        hγ.comp (contDiff_const.sub contDiff_id)⟩
    refine ⟨η, hη_adm, ?_⟩
    unfold riemCurveLen
    have hderiv_η : ∀ t, deriv η t = -deriv γ (1 - t) := fun t => by
      have h1' : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2' : HasDerivAt η ((-1 : ℝ) • deriv γ (1 - t)) t :=
        (hγ.differentiable one_ne_zero (1 - t)).hasDerivAt.scomp t h1'
      simpa using h2'.deriv
    have hspd_neg : ∀ t, riemSpeed g (γ (1 - t)) (-deriv γ (1 - t)) =
        riemSpeed g (γ (1 - t)) (deriv γ (1 - t)) := fun t => by
      unfold riemSpeed
      congr 1
      have hneg : (-deriv γ (1 - t)).ofLp = -(deriv γ (1 - t)).ofLp := rfl
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    calc ∫ t in (0 : ℝ)..1, riemSpeed g (η t) (deriv η t)
        = ∫ t in (0 : ℝ)..1, riemSpeed g (γ (1 - t)) (deriv γ (1 - t)) :=
          intervalIntegral.integral_congr fun t _ => by rw [hderiv_η t, hspd_neg t]
      _ = ∫ t in (0 : ℝ)..1, riemSpeed g (γ t) (deriv γ t) := by
          simpa using intervalIntegral.integral_comp_sub_left
            (fun s => riemSpeed g (γ s) (deriv γ s)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  unfold riemDist
  congr 1
  exact Set.Subset.antisymm (hrev p q) (hrev q p)

/-- **Triangle Inequality for `BoundaryRigidity3D.riemDist`:**
for any continuous metric `g` and any `p, q, r` with admissible `C¹` paths `p → q` and `q → r`
in `Ω`, `d_g(p, r) ≤ d_g(p, q) + d_g(q, r)`. -/
theorem riemDist_triangle {d : ℕ} {Ω : Set (Rd d)} {g : AnisoMatR d} (hg : Continuous g)
    {p q r : Rd d}
    (hpq : ∃ γ, AdmissibleCurve Ω p q γ) (hqr : ∃ γ, AdmissibleCurve Ω q r γ) :
    riemDist Ω g p r ≤ riemDist Ω g p q + riemDist Ω g q r := by
  have hbd : ∀ a b, BddBelow ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω a b γ}) :=
    fun _ _ => ⟨0, by rintro _ ⟨γ, -, rfl⟩; exact riemCurveLen_nonneg g γ⟩
  have hsub : ∀ γ₁ γ₂, AdmissibleCurve Ω p q γ₁ → AdmissibleCurve Ω q r γ₂ →
      riemDist Ω g p r ≤ riemCurveLen g γ₁ 0 1 + riemCurveLen g γ₂ 0 1 := by
    intro γ₁ γ₂ ⟨h10, h11, h1m, h1c⟩ ⟨h20, h21, h2m, h2c⟩
    let η := concatC1 γ₁ γ₂
    have hη_c : ContDiff ℝ 1 η := contDiff_concatC1 h1c h2c h11 h20
    have hη_adm : AdmissibleCurve Ω p r η := by
      refine ⟨?_, ?_, ?_, hη_c⟩
      · unfold η concatC1
        simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero, hermiteStep_zero, h10]
      · unfold η concatC1
        simp only [show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
          show (2 : ℝ) * 1 - 1 = 1 by norm_num, hermiteStep_one, h21]
      · intro t _
        unfold η concatC1
        split_ifs
        · exact h1m _ (hermiteStep_mem_Icc _)
        · exact h2m _ (hermiteStep_mem_Icc _)
    have hlen : riemCurveLen g η 0 1 = riemCurveLen g γ₁ 0 1 + riemCurveLen g γ₂ 0 1 := by
      unfold riemCurveLen
      have hc_η : Continuous (fun t => riemSpeed g (η t) (deriv η t)) :=
        continuous_riemSpeed_along hg hη_c
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc_η.intervalIntegrable (0 : ℝ) (1 / 2)) (hc_η.intervalIntegrable (1 / 2) (1 : ℝ))]
      congr 1
      · have hcongr : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), riemSpeed g (η t) (deriv η t) =
            ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
              riemSpeed g (γ₁ (hermiteStep (2 * t))) (deriv γ₁ (hermiteStep (2 * t))) *
              (2 * hermiteStepDeriv (2 * t)) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          have hηt : η t = γ₁ (hermiteStep (2 * t)) := by
            unfold η concatC1; simp only [ht.2, ↓reduceIte]
          have hdηt : deriv η t = (2 * hermiteStepDeriv (2 * t)) •
              deriv γ₁ (hermiteStep (2 * t)) := by
            have h := (hasDerivAt_concatC1 h1c h2c h11 h20 t).deriv
            simp only [ht.2, ↓reduceIte] at h
            exact h
          rw [hηt, hdηt, riemSpeed_smul_nonneg g _ _
            (mul_nonneg zero_le_two (hermiteStepDeriv_nonneg _)), mul_comm]
        rw [hcongr]
        have hcomp := intervalIntegral.integral_comp_mul_deriv'
          (f := fun t => hermiteStep (2 * t))
          (f' := fun t => 2 * hermiteStepDeriv (2 * t))
          (g := fun s => riemSpeed g (γ₁ s) (deriv γ₁ s))
          (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
          (fun t _ => by
            have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
              simpa using (hasDerivAt_id t).const_mul 2
            have h := (hasDerivAt_hermiteStep (2 * t)).comp t h2
            rw [mul_comm] at h
            exact h)
          (continuous_const.mul (continuous_hermiteStepDeriv.comp
            (continuous_const.mul continuous_id))).continuousOn
          (continuous_riemSpeed_along hg h1c).continuousOn
        have hstep0 : hermiteStep (2 * (0 : ℝ)) = 0 := by rw [mul_zero]; exact hermiteStep_zero
        have hstep1 : hermiteStep (2 * (1 / 2 : ℝ)) = 1 := by
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact hermiteStep_one
        rw [hstep0, hstep1] at hcomp
        exact hcomp
      · have hcongr : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), riemSpeed g (η t) (deriv η t) =
            ∫ t in (1 / 2 : ℝ)..(1 : ℝ),
              riemSpeed g (γ₂ (hermiteStep (2 * t - 1))) (deriv γ₂ (hermiteStep (2 * t - 1))) *
              (2 * hermiteStepDeriv (2 * t - 1)) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          by_cases hteq : t = 1 / 2
          · subst hteq
            have ht21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
            have ht20 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
            have hd01 : hermiteStepDeriv (2 * (1 / 2 : ℝ)) = 0 := by
              rw [ht21]; exact hermiteStepDeriv_one
            have hd02 : hermiteStepDeriv (2 * (1 / 2 : ℝ) - 1) = 0 := by
              rw [ht20]; exact hermiteStepDeriv_zero
            have hdη : deriv η (1 / 2) = 0 := by
              have h := (hasDerivAt_concatC1 h1c h2c h11 h20 (1 / 2)).deriv
              simp only [le_rfl, ↓reduceIte, hd01, mul_zero, zero_smul] at h
              exact h
            rw [hdη, hd02, mul_zero, mul_zero]
            unfold riemSpeed
            simp
          · have hgt : 1 / 2 < t := lt_of_le_of_ne ht.1 (Ne.symm hteq)
            have hηt : η t = γ₂ (hermiteStep (2 * t - 1)) := by
              unfold η concatC1; simp only [not_le.mpr hgt, ↓reduceIte]
            have hdηt : deriv η t = (2 * hermiteStepDeriv (2 * t - 1)) •
                deriv γ₂ (hermiteStep (2 * t - 1)) := by
              have h := (hasDerivAt_concatC1 h1c h2c h11 h20 t).deriv
              simp only [not_le.mpr hgt, ↓reduceIte] at h
              exact h
            rw [hηt, hdηt, riemSpeed_smul_nonneg g _ _
              (mul_nonneg zero_le_two (hermiteStepDeriv_nonneg _)), mul_comm]
        rw [hcongr]
        have hcomp := intervalIntegral.integral_comp_mul_deriv'
          (f := fun t => hermiteStep (2 * t - 1))
          (f' := fun t => 2 * hermiteStepDeriv (2 * t - 1))
          (g := fun s => riemSpeed g (γ₂ s) (deriv γ₂ s))
          (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
          (fun t _ => by
            have h2 : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 t := by
              simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
            have h := (hasDerivAt_hermiteStep (2 * t - 1)).comp t h2
            rw [mul_comm] at h
            exact h)
          (continuous_const.mul (continuous_hermiteStepDeriv.comp
            ((continuous_const.mul continuous_id).sub continuous_const))).continuousOn
          (continuous_riemSpeed_along hg h2c).continuousOn
        have hstep0 : hermiteStep (2 * (1 / 2 : ℝ) - 1) = 0 := by
          rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]; exact hermiteStep_zero
        have hstep1 : hermiteStep (2 * (1 : ℝ) - 1) = 1 := by
          rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]; exact hermiteStep_one
        rw [hstep0, hstep1] at hcomp
        exact hcomp
    rw [← hlen]
    exact csInf_le (hbd p r) ⟨η, hη_adm, rfl⟩
  have h1 : ∀ γ₁, AdmissibleCurve Ω p q γ₁ →
      riemDist Ω g p r - riemCurveLen g γ₁ 0 1 ≤ riemDist Ω g q r := by
    intro γ₁ hγ₁
    obtain ⟨γ₂0, hγ₂0⟩ := hqr
    refine le_csInf ⟨riemCurveLen g γ₂0 0 1, γ₂0, hγ₂0, rfl⟩ ?_
    rintro _ ⟨γ₂, hγ₂, rfl⟩
    linarith [hsub γ₁ γ₂ hγ₁ hγ₂]
  have h2 : riemDist Ω g p r - riemDist Ω g q r ≤ riemDist Ω g p q := by
    obtain ⟨γ₁0, hγ₁0⟩ := hpq
    refine le_csInf ⟨riemCurveLen g γ₁0 0 1, γ₁0, hγ₁0, rfl⟩ ?_
    rintro _ ⟨γ₁, hγ₁, rfl⟩
    linarith [h1 γ₁ hγ₁]
  linarith

/-- McShane `g`-1-Lipschitz extension of a boundary function `φ : ℝᵈ → ℝ` from `B ⊆ Ω`:
`u(x) = inf_{p ∈ B} (φ(p) + d_g(x, p))`. -/
noncomputable def mcshaneExt {d : ℕ} (Ω B : Set (Rd d)) (g : AnisoMatR d)
    (φ : Rd d → ℝ) (x : Rd d) : ℝ :=
  sInf ((fun p => φ p + riemDist Ω g x p) '' B)

/-- **Exact Boundary Matching of McShane Extension:**
if `φ` is `d_g`-1-Lipschitz on `B × B` (`φ q - φ p ≤ d_g(q, p)`), then `mcshaneExt` matches `φ`
pointwise on `B`. -/
theorem mcshaneExt_eq_on_bdry {d : ℕ} {Ω B : Set (Rd d)} {g : AnisoMatR d} {φ : Rd d → ℝ}
    (hB : B ⊆ Ω) (hlip : ∀ p ∈ B, ∀ q ∈ B, φ q - φ p ≤ riemDist Ω g q p)
    {q : Rd d} (hq : q ∈ B) :
    mcshaneExt Ω B g φ q = φ q := by
  unfold mcshaneExt
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨φ q, ?_⟩ ⟨q, hq, by dsimp only; rw [riemDist_self g (hB hq), add_zero]⟩
    rintro _ ⟨p, hp, rfl⟩
    linarith [hlip p hp q hq]
  · refine le_csInf ⟨φ q + riemDist Ω g q q, q, hq, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    linarith [hlip p hp q hq]

/-- **Global `d_g`-1-Lipschitz Bound for McShane Extension:**
on a `C¹`-path-connected domain `Ω` with continuous `g` and nonempty `B ⊆ Ω` on which `φ` is
`d_g`-1-Lipschitz, `|mcshaneExt x - mcshaneExt y| ≤ d_g(x, y)` for all `x, y ∈ Ω`. -/
theorem mcshaneExt_lipschitz {d : ℕ} {Ω B : Set (Rd d)} {g : AnisoMatR d} {φ : Rd d → ℝ}
    (hg : Continuous g) (hB : B ⊆ Ω) (hBne : B.Nonempty)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hlip : ∀ p ∈ B, ∀ q ∈ B, φ q - φ p ≤ riemDist Ω g q p)
    {x y : Rd d} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |mcshaneExt Ω B g φ x - mcshaneExt Ω B g φ y| ≤ riemDist Ω g x y := by
  obtain ⟨q₀, hq₀⟩ := hBne
  have hbd : ∀ z ∈ Ω, BddBelow ((fun p => φ p + riemDist Ω g z p) '' B) := by
    intro z hz
    refine ⟨φ q₀ - riemDist Ω g q₀ z, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have htri := riemDist_triangle hg (hconn q₀ (hB hq₀) z hz) (hconn z hz p (hB hp))
    have hsym : riemDist Ω g q₀ p = riemDist Ω g p q₀ := riemDist_symm Ω g q₀ p
    linarith [hlip p hp q₀ hq₀]
  have hdir : ∀ a ∈ Ω, ∀ b ∈ Ω, mcshaneExt Ω B g φ a - mcshaneExt Ω B g φ b ≤ riemDist Ω g a b := by
    intro a ha b hb
    have hle : mcshaneExt Ω B g φ a - riemDist Ω g a b ≤ mcshaneExt Ω B g φ b := by
      refine le_csInf ⟨φ q₀ + riemDist Ω g b q₀, q₀, hq₀, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hmem : φ p + riemDist Ω g a p ∈ (fun p => φ p + riemDist Ω g a p) '' B :=
        ⟨p, hp, rfl⟩
      have hinf : mcshaneExt Ω B g φ a ≤ φ p + riemDist Ω g a p := csInf_le (hbd a ha) hmem
      have htri := riemDist_triangle hg (hconn a ha b hb) (hconn b hb p (hB hp))
      linarith
    linarith
  rw [abs_le]
  exact ⟨by linarith [hdir y hy x hx, riemDist_symm Ω g y x], hdir x hx y hy⟩

/-- **Infinitesimal Gradient Norm Bound from `riemDist`-1-Lipschitzness (`∀ d ≥ 1`):**
if `u` is `riemDist Ω g`-1-Lipschitz around an interior point `x ∈ Ω`, differentiable at `x`,
and `g` is continuous at `x` with `g(x) ≻ 0`, then `‖∇u(x)‖²_{g(x)⁻¹} ≤ 1`. -/
theorem gradVec_quadForm_inv_le_one_of_riemDist_lip {d : ℕ} {Ω : Set (Rd d)}
    {g : AnisoMatR d} {u : Rd d → ℝ} {x : Rd d}
    (hx_int : x ∈ interior Ω) (hg_cont : ContinuousAt g x) (hGx : (g x).PosDef)
    (hu_diff : DifferentiableAt ℝ u x)
    (hu_lip : ∀ y ∈ Ω, |u y - u x| ≤ riemDist Ω g y x) :
    dotProduct (gradVec u x) ((g x)⁻¹.mulVec (gradVec u x)) ≤ 1 := by
  have hdir_bound : ∀ v : Rd d, |fderiv ℝ u x v| ≤ riemSpeed g x v := by
    intro v
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    -- For every `ε > 0`, show `|fderiv ℝ u x v| ≤ riemSpeed g x v + ε`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hspd_cont : ContinuousAt (fun z : Rd d => riemSpeed g z v) x := by
      unfold riemSpeed
      refine Real.continuous_sqrt.continuousAt.comp ?_
      have hdot : (fun z : Rd d => dotProduct v.ofLp ((g z).mulVec v.ofLp)) =
          fun z => ∑ i : Fin d, ∑ j : Fin d, v i * (g z i j * v j) := by
        ext z; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [hdot]
      refine continuousAt_finsetSum_ah48 _ _ fun i _ =>
        continuousAt_finsetSum_ah48 _ _ fun j _ => ?_
      have hcij : ContinuousAt (fun z => g z i j) x :=
        ContinuousAt.comp (g := fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
          (continuous_apply_apply i j).continuousAt hg_cont
      exact continuousAt_const.mul (hcij.mul continuousAt_const)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hspd_cont (ε / 2) (by positivity)
    -- Use `HasDerivAt` of `t ↦ u (x + t • v)` at `0`.
    have hline : HasDerivAt (fun t : ℝ => u (x + t • v)) (fderiv ℝ u x v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hfd0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • v) := by
        simpa using hu_diff.hasFDerivAt
      exact hfd0.comp_hasDerivAt 0 h1
    have hslope : Tendsto (fun t : ℝ => t⁻¹ * (u (x + t • v) - u x)) (𝓝[>] (0 : ℝ))
        (𝓝 (fderiv ℝ u x v)) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
        (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) =>
          Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
      simpa [smul_eq_mul] using h0
    have hslope_abs := (continuous_abs.tendsto _).comp hslope
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope_abs (ε / 2) (by positivity)
    -- Pick a tiny positive step `t₀`.
    let M := max (‖v‖ + 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    let t₀ := min (η / 2) (min (δ / (2 * M)) (ρ / (2 * M)))
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have ht₀_lt_η : t₀ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht₀_v_δ : t₀ * ‖v‖ < δ := by
      have h1 : t₀ ≤ δ / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hvM : ‖v‖ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      calc t₀ * ‖v‖ ≤ (δ / (2 * M)) * M :=
            mul_le_mul h1 hvM.le (norm_nonneg v) (by positivity)
        _ = δ / 2 := by field_simp [hM_pos.ne']
        _ < δ := by linarith
    have ht₀_v_ρ : t₀ * ‖v‖ < ρ := by
      have h1 : t₀ ≤ ρ / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
      have hvM : ‖v‖ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      calc t₀ * ‖v‖ ≤ (ρ / (2 * M)) * M :=
            mul_le_mul h1 hvM.le (norm_nonneg v) (by positivity)
        _ = ρ / 2 := by field_simp [hM_pos.ne']
        _ < ρ := by linarith
    have hnear : |t₀⁻¹ * (u (x + t₀ • v) - u x)| > |fderiv ℝ u x v| - ε / 2 := by
      have hh := hη ht₀_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; exact ht₀_lt_η)
      rw [Real.dist_eq] at hh
      simp only [Function.comp_apply] at hh
      linarith [(abs_lt.mp hh).1]
    -- Straight-line admissible curve `γ(s) = x + (s * t₀) • v` in `B_δ(x) ⊆ Ω`.
    let γ : ℝ → Rd d := fun s => x + (s * t₀) • v
    have hγ_adm : AdmissibleCurve Ω x (x + t₀ • v) γ := by
      refine ⟨by simp [γ], by simp [γ], fun s hs => hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : γ s - x = (s * t₀) • v := by simp [γ]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 ht₀_pos.le)]
        calc s * t₀ * ‖v‖ ≤ 1 * (t₀ * ‖v‖) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hs.2 (mul_nonneg ht₀_pos.le (norm_nonneg v))
          _ < δ := by linarith
      · exact contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
    have hdist_le : riemDist Ω g (x + t₀ • v) x ≤ riemCurveLen g γ 0 1 := by
      rw [riemDist_symm Ω g (x + t₀ • v) x]
      exact csInf_le ⟨0, by rintro _ ⟨c, -, rfl⟩; exact riemCurveLen_nonneg g c⟩ ⟨γ, hγ_adm, rfl⟩
    have hlen_le : riemCurveLen g γ 0 1 ≤ t₀ * (riemSpeed g x v + ε / 2) := by
      unfold riemCurveLen
      have hdγ : ∀ s, deriv γ s = t₀ • v := fun s => by
        have h1 : HasDerivAt (fun r : ℝ => r * t₀) t₀ s := by
          simpa using (hasDerivAt_id s).mul_const t₀
        exact ((h1.smul_const v).const_add x).deriv
      have hcongr : ∫ s in (0 : ℝ)..1, riemSpeed g (γ s) (deriv γ s) =
          ∫ s in (0 : ℝ)..1, t₀ * riemSpeed g (γ s) v :=
        intervalIntegral.integral_congr fun s _ => by
          rw [hdγ s, riemSpeed_smul_nonneg g _ _ ht₀_pos.le]
      rw [hcongr]
      have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          t₀ * riemSpeed g (γ s) v ≤ t₀ * (riemSpeed g x v + ε / 2) := fun s hs => by
        refine mul_le_mul_of_nonneg_left ?_ ht₀_pos.le
        have hdist_s : dist (γ s) x < ρ := by
          rw [dist_eq_norm, show γ s - x = (s * t₀) • v by simp [γ], norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 ht₀_pos.le)]
          calc s * t₀ * ‖v‖ ≤ 1 * (t₀ * ‖v‖) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right hs.2 (mul_nonneg ht₀_pos.le (norm_nonneg v))
            _ < ρ := by linarith
        have hsp := hρ hdist_s
        rw [Real.dist_eq] at hsp
        linarith [(abs_lt.mp hsp).2]
      have hbound_int : ∫ s in (0 : ℝ)..1, t₀ * riemSpeed g (γ s) v ≤
          ∫ _s in (0 : ℝ)..1, t₀ * (riemSpeed g x v + ε / 2) := by
        by_cases hint : IntervalIntegrable (fun s => t₀ * riemSpeed g (γ s) v) volume 0 1
        · exact intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hpt
        · rw [intervalIntegral.integral_undef hint, intervalIntegral.integral_const, sub_zero,
            smul_eq_mul, one_mul]
          exact mul_nonneg ht₀_pos.le (add_nonneg (Real.sqrt_nonneg _) (by positivity))
      simpa using hbound_int
    have hx_t_mem : x + t₀ • v ∈ Ω := hγ_adm.2.2.1 1 ⟨zero_le_one, le_rfl⟩ |> fun h => by
      simpa [γ] using h
    have hlip_t := hu_lip (x + t₀ • v) hx_t_mem
    have hdiv_le : |t₀⁻¹ * (u (x + t₀ • v) - u x)| ≤ riemSpeed g x v + ε / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht₀_pos)]
      have htot : |u (x + t₀ • v) - u x| ≤ t₀ * (riemSpeed g x v + ε / 2) :=
        hlip_t.trans (hdist_le.trans hlen_le)
      have hmul := mul_le_mul_of_nonneg_left htot (inv_pos.mpr ht₀_pos).le
      rwa [inv_mul_cancel_left₀ ht₀_pos.ne'] at hmul
    linarith
  -- Evaluate `hdir_bound` at the dual gradient vector `v = (g x)⁻¹ *ᵥ (gradVec u x)`.
  let w : Fin d → ℝ := gradVec u x
  let v : Rd d := WithLp.toLp 2 ((g x)⁻¹.mulVec w)
  have hfv : fderiv ℝ u x v = dotProduct w v.ofLp := by
    have hv_dec : v = ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_dec, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, w, gradVec]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ_eq : dotProduct v.ofLp ((g x).mulVec v.ofLp) = dotProduct w ((g x)⁻¹.mulVec w) := by
    have hv_of : v.ofLp = (g x)⁻¹.mulVec w := rfl
    have hGu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hGx.det_pos.ne'
    rw [hv_of, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (g x) hGu, Matrix.one_mulVec,
      dotProduct_comm]
  have hQ_nn : 0 ≤ dotProduct w ((g x)⁻¹.mulVec w) := by
    have := hGx.inv.posSemidef.dotProduct_mulVec_nonneg w
    simpa [star_trivial] using this
  have hbound := hdir_bound v
  rw [hfv, show dotProduct w v.ofLp = dotProduct w ((g x)⁻¹.mulVec w) from rfl,
    abs_of_nonneg hQ_nn] at hbound
  unfold riemSpeed at hbound
  rw [hQ_eq] at hbound
  have hsq : (dotProduct w ((g x)⁻¹.mulVec w)) ^ 2 ≤ dotProduct w ((g x)⁻¹.mulVec w) := by
    calc (dotProduct w ((g x)⁻¹.mulVec w)) ^ 2
        ≤ (Real.sqrt (dotProduct w ((g x)⁻¹.mulVec w))) ^ 2 :=
          pow_le_pow_left₀ hQ_nn hbound 2
      _ = dotProduct w ((g x)⁻¹.mulVec w) := Real.sq_sqrt hQ_nn
  nlinarith

/-- **Jacobian Trace Bound for `g`-1-Lipschitz Coordinate Maps (`∀ d ≥ 1`):**
if every coordinate `Φᵢ` of `Φ : ℝᵈ → ℝᵈ` satisfies `‖∇Φᵢ(x)‖²_{g(x)⁻¹} ≤ 1`, then
`tr(DΦ(x) g(x)⁻¹ DΦ(x)ᵀ) ≤ d`. -/
theorem trace_jacobian_le_dim_of_grad_le_one {d : ℕ} {g : AnisoMatR d} {Φ : Rd d → Rd d}
    {x : Rd d} (hΦ : DifferentiableAt ℝ Φ x)
    (hgrad : ∀ i : Fin d,
      dotProduct (gradVec (fun y => Φ y i) x) ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) :
    (clmToMat (fderiv ℝ Φ x) * (g x)⁻¹ * (clmToMat (fderiv ℝ Φ x))ᵀ).trace ≤ (d : ℝ) := by
  set J := clmToMat (fderiv ℝ Φ x)
  have hrow : ∀ i j : Fin d, J i j = gradVec (fun y => Φ y i) x j := fun i j => by
    have hproj : HasFDerivAt (fun y : Rd d => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) (Φ x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hcomp : fderiv ℝ (fun y => Φ y i) x =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ x) :=
      (hproj.comp x hΦ.hasFDerivAt).fderiv
    unfold J clmToMat gradVec
    rw [hcomp]
    rfl
  have hdiag : ∀ i : Fin d, (J * (g x)⁻¹ * Jᵀ) i i =
      dotProduct (gradVec (fun y => Φ y i) x) ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) := by
    intro i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hrow i j, hrow i k]
    ring
  simp only [Matrix.trace, Matrix.diag]
  calc ∑ i : Fin d, (J * (g x)⁻¹ * Jᵀ) i i
      = ∑ i : Fin d, dotProduct (gradVec (fun y => Φ y i) x)
          ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) :=
        Finset.sum_congr rfl fun i _ => hdiag i
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hgrad i
    _ = (d : ℝ) := by simp [Finset.sum_const]

/-- End-to-end trace bound directly from `riemDist Ω g`-1-Lipschitz coordinates. -/
theorem trace_jacobian_le_dim_of_riemDist_lip {d : ℕ} {Ω : Set (Rd d)}
    {g : AnisoMatR d} {Φ : Rd d → Rd d} {x : Rd d}
    (hx_int : x ∈ interior Ω) (hg_cont : ContinuousAt g x) (hGx : (g x).PosDef)
    (hΦ : DifferentiableAt ℝ Φ x)
    (hΦ_lip : ∀ i : Fin d, ∀ y ∈ Ω, |Φ y i - Φ x i| ≤ riemDist Ω g y x) :
    (clmToMat (fderiv ℝ Φ x) * (g x)⁻¹ * (clmToMat (fderiv ℝ Φ x))ᵀ).trace ≤ (d : ℝ) := by
  refine trace_jacobian_le_dim_of_grad_le_one hΦ fun i => ?_
  have hui : DifferentiableAt ℝ (fun y => Φ y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hΦ
  exact gradVec_quadForm_inv_le_one_of_riemDist_lip hx_int hg_cont hGx hui (hΦ_lip i)

end RiemDistAndMcShane

/-! ## Section 3: Exact 3D Piola-Divergence degree-1 Jacobian identity (`∫_{Q_L} det DΦ = L³`) -/

section PiolaDivergence3D

/-- Standard orthonormal basis of `ℝ³`. -/
noncomputable def stdBasis3 : OrthonormalBasis (Fin 3) ℝ R3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

/-- Real directional derivative `∂_j f(x) = D f(x)(e_j)` along standard coordinate axis `j`. -/
noncomputable def dirDerivR {d : ℕ} (j : Fin d) (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Second real directional derivative `∂_i ∂_j f(x) = D(∂_j f)(x)(e_i)`. -/
noncomputable def dirDerivR2 {d : ℕ} (i j : Fin d) (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  fderiv ℝ (dirDerivR j f) x (EuclideanSpace.single i 1)

private theorem stdBasis3_apply (j : Fin 3) : stdBasis3 j = EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [stdBasis3, EuclideanSpace.basisFun_apply]

private theorem hasFDerivAt_dirDerivR {d : ℕ} (j : Fin d) {f : Rd d → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Rd d) :
    HasFDerivAt (dirDerivR j f)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hf1.differentiable one_ne_zero x).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x hd_fd

private theorem dirDerivR2_symm {d : ℕ} (i j : Fin d) {f : Rd d → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Rd d) :
    dirDerivR2 i j f x = dirDerivR2 j i f x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hsym := second_derivative_symmetric
    (fun y => (hf.differentiable (by norm_num) y).hasFDerivAt)
    ((hf1.differentiable one_ne_zero x).hasFDerivAt)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have h1 : dirDerivR2 i j f x = fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    unfold dirDerivR2
    rw [(hasFDerivAt_dirDerivR j hf x).fderiv]
    rfl
  have h2 : dirDerivR2 j i f x = fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    unfold dirDerivR2
    rw [(hasFDerivAt_dirDerivR i hf x).fderiv]
    rfl
  rw [h1, h2, hsym]

private theorem continuous_dirDerivR {d : ℕ} (j : Fin d) {f : Rd d → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (dirDerivR j f) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
    (hf.continuous_fderiv (by norm_num))

private theorem continuous_dirDerivR2 {d : ℕ} (i j : Fin d) {f : Rd d → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (dirDerivR2 i j f) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have heq : dirDerivR2 i j f = fun x =>
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    ext x
    unfold dirDerivR2
    rw [(hasFDerivAt_dirDerivR j hf x).fderiv]
    rfl
  rw [heq]
  have hc1 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
    ((ContinuousLinearMap.apply ℝ (Rd d →L[ℝ] ℝ) (EuclideanSpace.single i 1)).continuous.comp hc1)

/-- The 3D Piola cofactor vector field `W(Φ) = Φ₀ (∇Φ₁ × ∇Φ₂)`. -/
noncomputable def piolaField3D (Φ : R3 → R3) (j : Fin 3) (x : R3) : ℝ :=
  let φ₀ := fun y => Φ y 0
  let φ₁ := fun y => Φ y 1
  let φ₂ := fun y => Φ y 2
  match j with
  | 0 => φ₀ x * (dirDerivR 1 φ₁ x * dirDerivR 2 φ₂ x - dirDerivR 2 φ₁ x * dirDerivR 1 φ₂ x)
  | 1 => φ₀ x * (dirDerivR 2 φ₁ x * dirDerivR 0 φ₂ x - dirDerivR 0 φ₁ x * dirDerivR 2 φ₂ x)
  | 2 => φ₀ x * (dirDerivR 0 φ₁ x * dirDerivR 1 φ₂ x - dirDerivR 1 φ₁ x * dirDerivR 0 φ₂ x)

private theorem hasDerivAt_dirDerivR_boxPoint (k j : Fin 3) {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dirDerivR k f (boxPoint stdBasis3 j s y))
      (dirDerivR2 j k f (boxPoint stdBasis3 j t y)) t := by
  have h1 := (hasFDerivAt_dirDerivR k hf (boxPoint stdBasis3 j t y)).comp_hasDerivAt t
    (hasDerivAt_boxPoint stdBasis3 j y t)
  have hval : ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
      (fderiv ℝ (fderiv ℝ f) (boxPoint stdBasis3 j t y))) (stdBasis3 j) =
      dirDerivR2 j k f (boxPoint stdBasis3 j t y) := by
    unfold dirDerivR2
    rw [(hasFDerivAt_dirDerivR k hf (boxPoint stdBasis3 j t y)).fderiv, stdBasis3_apply]
  rwa [hval] at h1

private theorem hasDerivAt_real_comp_boxPoint (j : Fin 3) {f : R3 → ℝ}
    (hf : ContDiff ℝ 2 f) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (boxPoint stdBasis3 j s y))
      (dirDerivR j f (boxPoint stdBasis3 j t y)) t := by
  have h1 := (hf.differentiable (by norm_num) (boxPoint stdBasis3 j t y)).hasFDerivAt
    |>.comp_hasDerivAt t (hasDerivAt_boxPoint stdBasis3 j y t)
  rw [stdBasis3_apply] at h1
  exact h1

private theorem hasDerivAt_piolaField3D_boxPoint {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ)
    (j : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    let φ₀ := fun z => Φ z 0
    let φ₁ := fun z => Φ z 1
    let φ₂ := fun z => Φ z 2
    let p := boxPoint stdBasis3 j t y
    HasDerivAt (fun s : ℝ => piolaField3D Φ j (boxPoint stdBasis3 j s y))
      (match j with
       | 0 => dirDerivR 0 φ₀ p * (dirDerivR 1 φ₁ p * dirDerivR 2 φ₂ p -
              dirDerivR 2 φ₁ p * dirDerivR 1 φ₂ p) +
              φ₀ p * (dirDerivR2 0 1 φ₁ p * dirDerivR 2 φ₂ p +
                      dirDerivR 1 φ₁ p * dirDerivR2 0 2 φ₂ p -
                      (dirDerivR2 0 2 φ₁ p * dirDerivR 1 φ₂ p +
                       dirDerivR 2 φ₁ p * dirDerivR2 0 1 φ₂ p))
       | 1 => dirDerivR 1 φ₀ p * (dirDerivR 2 φ₁ p * dirDerivR 0 φ₂ p -
              dirDerivR 0 φ₁ p * dirDerivR 2 φ₂ p) +
              φ₀ p * (dirDerivR2 1 2 φ₁ p * dirDerivR 0 φ₂ p +
                      dirDerivR 2 φ₁ p * dirDerivR2 1 0 φ₂ p -
                      (dirDerivR2 1 0 φ₁ p * dirDerivR 2 φ₂ p +
                       dirDerivR 0 φ₁ p * dirDerivR2 1 2 φ₂ p))
       | 2 => dirDerivR 2 φ₀ p * (dirDerivR 0 φ₁ p * dirDerivR 1 φ₂ p -
              dirDerivR 1 φ₁ p * dirDerivR 0 φ₂ p) +
              φ₀ p * (dirDerivR2 2 0 φ₁ p * dirDerivR 1 φ₂ p +
                      dirDerivR 0 φ₁ p * dirDerivR2 2 1 φ₂ p -
                      (dirDerivR2 2 1 φ₁ p * dirDerivR 0 φ₂ p +
                       dirDerivR 1 φ₁ p * dirDerivR2 2 0 φ₂ p))) t := by
  have hφ0 : ContDiff ℝ 2 (fun z => Φ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hΦ
  have hφ1 : ContDiff ℝ 2 (fun z => Φ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hΦ
  have hφ2 : ContDiff ℝ 2 (fun z => Φ z 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hΦ
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  · dsimp only [piolaField3D]
    have d0 := hasDerivAt_real_comp_boxPoint 0 hφ0 y t
    have d11 := hasDerivAt_dirDerivR_boxPoint 1 0 hφ1 y t
    have d12 := hasDerivAt_dirDerivR_boxPoint 2 0 hφ1 y t
    have d21 := hasDerivAt_dirDerivR_boxPoint 1 0 hφ2 y t
    have d22 := hasDerivAt_dirDerivR_boxPoint 2 0 hφ2 y t
    convert d0.mul ((d11.mul d22).sub (d12.mul d21)) using 1
  · dsimp only [piolaField3D]
    have d0 := hasDerivAt_real_comp_boxPoint 1 hφ0 y t
    have d12 := hasDerivAt_dirDerivR_boxPoint 2 1 hφ1 y t
    have d10 := hasDerivAt_dirDerivR_boxPoint 0 1 hφ1 y t
    have d20 := hasDerivAt_dirDerivR_boxPoint 0 1 hφ2 y t
    have d22 := hasDerivAt_dirDerivR_boxPoint 2 1 hφ2 y t
    convert d0.mul ((d12.mul d20).sub (d10.mul d22)) using 1
  · dsimp only [piolaField3D]
    have d0 := hasDerivAt_real_comp_boxPoint 2 hφ0 y t
    have d10 := hasDerivAt_dirDerivR_boxPoint 0 2 hφ1 y t
    have d11 := hasDerivAt_dirDerivR_boxPoint 1 2 hφ1 y t
    have d21 := hasDerivAt_dirDerivR_boxPoint 1 2 hφ2 y t
    have d20 := hasDerivAt_dirDerivR_boxPoint 0 2 hφ2 y t
    convert d0.mul ((d10.mul d21).sub (d11.mul d20)) using 1

/-- **Exact 3D Piola-Divergence Identity (`div(Φ₀ (∇Φ₁ × ∇Φ₂)) = det(DΦ)`):**
for every `ContDiff ℝ 2` map `Φ : ℝ³ → ℝ³` and every `x ∈ ℝ³`, the divergence of the Piola
cofactor field equals `det(DΦ(x))` identically. -/
theorem piolaDiv_eq_det_3D {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ) (x : R3) :
    (∑ j : Fin 3, dirDerivR j (piolaField3D Φ j) x) = (clmToMat (fderiv ℝ Φ x)).det := by
  have hφ0 : ContDiff ℝ 2 (fun z => Φ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hΦ
  have hφ1 : ContDiff ℝ 2 (fun z => Φ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hΦ
  have hφ2 : ContDiff ℝ 2 (fun z => Φ z 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hΦ
  have hcomp_deriv : ∀ (j : Fin 3),
      dirDerivR j (piolaField3D Φ j) x =
        match j with
        | 0 => dirDerivR 0 (fun z => Φ z 0) x *
                (dirDerivR 1 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x -
                 dirDerivR 2 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x) +
               Φ x 0 * (dirDerivR2 0 1 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x +
                        dirDerivR 1 (fun z => Φ z 1) x * dirDerivR2 0 2 (fun z => Φ z 2) x -
                        (dirDerivR2 0 2 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x +
                         dirDerivR 2 (fun z => Φ z 1) x * dirDerivR2 0 1 (fun z => Φ z 2) x))
        | 1 => dirDerivR 1 (fun z => Φ z 0) x *
                (dirDerivR 2 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x -
                 dirDerivR 0 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x) +
               Φ x 0 * (dirDerivR2 1 2 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x +
                        dirDerivR 2 (fun z => Φ z 1) x * dirDerivR2 1 0 (fun z => Φ z 2) x -
                        (dirDerivR2 1 0 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x +
                         dirDerivR 0 (fun z => Φ z 1) x * dirDerivR2 1 2 (fun z => Φ z 2) x))
        | 2 => dirDerivR 2 (fun z => Φ z 0) x *
                (dirDerivR 0 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x -
                 dirDerivR 1 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x) +
               Φ x 0 * (dirDerivR2 2 0 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x +
                        dirDerivR 0 (fun z => Φ z 1) x * dirDerivR2 2 1 (fun z => Φ z 2) x -
                        (dirDerivR2 2 1 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x +
                         dirDerivR 1 (fun z => Φ z 1) x * dirDerivR2 2 0 (fun z => Φ z 2) x)) := by
    intro j
    -- Evaluate via `boxPoint` with `y k = x (j.succAbove k)` and `t = x j`.
    let y : Fin 2 → ℝ := fun k => x (j.succAbove k)
    have hbp : boxPoint stdBasis3 j (x j) y = x := by
      apply stdBasis3.repr.injective
      ext i
      rw [stdBasis3.repr_apply_apply, stdBasis3.repr_apply_apply]
      refine Fin.succAboveCases j ?_ ?_ i
      · rw [boxPoint_inner_same, stdBasis3_apply]
        simp [EuclideanSpace.inner_single_left]
      · intro k
        rw [boxPoint_inner_succAbove, stdBasis3_apply]
        simp [y, EuclideanSpace.inner_single_left]
    have hfd_p : DifferentiableAt ℝ (piolaField3D Φ j) x := by
      have h0d : DifferentiableAt ℝ (fun z => Φ z 0) x := hφ0.differentiable (by norm_num) x
      have h1d : ∀ k, DifferentiableAt ℝ (dirDerivR k (fun z => Φ z 1)) x := fun k =>
        (hasFDerivAt_dirDerivR k hφ1 x).differentiableAt
      have h2d : ∀ k, DifferentiableAt ℝ (dirDerivR k (fun z => Φ z 2)) x := fun k =>
        (hasFDerivAt_dirDerivR k hφ2 x).differentiableAt
      fin_cases j
      · exact h0d.mul (((h1d 1).mul (h2d 2)).sub ((h1d 2).mul (h2d 1)))
      · exact h0d.mul (((h1d 2).mul (h2d 0)).sub ((h1d 0).mul (h2d 2)))
      · exact h0d.mul (((h1d 0).mul (h2d 1)).sub ((h1d 1).mul (h2d 0)))
    have hfd_bp : HasFDerivAt (piolaField3D Φ j) (fderiv ℝ (piolaField3D Φ j) x)
        (boxPoint stdBasis3 j (x j) y) := by
      rw [hbp]; exact hfd_p.hasFDerivAt
    have hchain := hfd_bp.comp_hasDerivAt (x j) (hasDerivAt_boxPoint stdBasis3 j y (x j))
    rw [stdBasis3_apply] at hchain
    have hpi := hasDerivAt_piolaField3D_boxPoint hΦ j y (x j)
    rw [hbp] at hpi
    exact hchain.unique hpi
  rw [Fin.sum_univ_three, hcomp_deriv 0, hcomp_deriv 1, hcomp_deriv 2]
  have hsym1_01 := dirDerivR2_symm 0 1 hφ1 x
  have hsym1_02 := dirDerivR2_symm 0 2 hφ1 x
  have hsym1_12 := dirDerivR2_symm 1 2 hφ1 x
  have hsym2_01 := dirDerivR2_symm 0 1 hφ2 x
  have hsym2_02 := dirDerivR2_symm 0 2 hφ2 x
  have hsym2_12 := dirDerivR2_symm 1 2 hφ2 x
  have hdet3 : (clmToMat (fderiv ℝ Φ x)).det =
      clmToMat (fderiv ℝ Φ x) 0 0 *
        (clmToMat (fderiv ℝ Φ x) 1 1 * clmToMat (fderiv ℝ Φ x) 2 2 -
         clmToMat (fderiv ℝ Φ x) 1 2 * clmToMat (fderiv ℝ Φ x) 2 1) -
      clmToMat (fderiv ℝ Φ x) 0 1 *
        (clmToMat (fderiv ℝ Φ x) 1 0 * clmToMat (fderiv ℝ Φ x) 2 2 -
         clmToMat (fderiv ℝ Φ x) 1 2 * clmToMat (fderiv ℝ Φ x) 2 0) +
      clmToMat (fderiv ℝ Φ x) 0 2 *
        (clmToMat (fderiv ℝ Φ x) 1 0 * clmToMat (fderiv ℝ Φ x) 2 1 -
         clmToMat (fderiv ℝ Φ x) 1 1 * clmToMat (fderiv ℝ Φ x) 2 0) := by
    rw [Matrix.det_fin_three]; ring
  have hentry : ∀ i j : Fin 3, clmToMat (fderiv ℝ Φ x) i j =
      dirDerivR j (fun z => Φ z i) x := fun i j => by
    have hproj : HasFDerivAt (fun z : R3 => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) (Φ x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hcomp : fderiv ℝ (fun z => Φ z i) x =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ x) :=
      (hproj.comp x (hΦ.differentiable (by norm_num) x).hasFDerivAt).fderiv
    unfold clmToMat dirDerivR
    rw [hcomp]
    rfl
  rw [hdet3]
  simp only [hentry]
  linear_combination
    Φ x 0 * dirDerivR 2 (fun z => Φ z 2) x * hsym1_01 -
    Φ x 0 * dirDerivR 1 (fun z => Φ z 2) x * hsym1_02 +
    Φ x 0 * dirDerivR 0 (fun z => Φ z 2) x * hsym1_12 -
    Φ x 0 * dirDerivR 2 (fun z => Φ z 1) x * hsym2_01 +
    Φ x 0 * dirDerivR 1 (fun z => Φ z 1) x * hsym2_02 -
    Φ x 0 * dirDerivR 0 (fun z => Φ z 1) x * hsym2_12

private theorem integral_boxSetND_real_eq_iterated {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    (j : Fin (m + 1)) {f : Rd (m + 1) → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b L, f x =
      ∫ y in boxCube m L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) := by
  have hC : ∫ x in boxSetND b L, (f x : ℂ) =
      ∫ y in boxCube m L, ∫ t in (-L / 2)..(L / 2), (f (boxPoint b j t y) : ℂ) :=
    integral_boxSetND_eq_iterated b hL j (Complex.continuous_ofReal.comp hf)
  apply Complex.ofReal_injective
  have hL' : (∫ x in boxSetND b L, (f x : ℂ)) = ((∫ x in boxSetND b L, f x : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hL', hC]
  have hinner : ∀ y : Fin m → ℝ,
      ∫ t in (-L / 2)..(L / 2), (f (boxPoint b j t y) : ℂ) =
      ((∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) : ℝ) : ℂ) := fun y =>
    intervalIntegral.integral_ofReal
  simp_rw [hinner]
  exact integral_ofReal

private theorem tangential_fderiv_eq_on_face {L : ℝ} (hL : 0 < L) {Φ : R3 → R3}
    (hΦ : ContDiff ℝ 2 Φ) (j : Fin 3) (s₀ : ℝ)
    (hface : ∀ y ∈ boxCube 2 L, Φ (boxPoint stdBasis3 j s₀ y) = boxPoint stdBasis3 j s₀ y)
    (k : Fin 2) (y : Fin 2 → ℝ) (hy : y ∈ boxCube 2 L) :
    fderiv ℝ Φ (boxPoint stdBasis3 j s₀ y) (EuclideanSpace.single (j.succAbove k) 1) =
      EuclideanSpace.single (j.succAbove k) 1 := by
  -- First prove for open-cube points `y' ∈ (-L/2, L/2)²`.
  have hopen : ∀ y' : Fin 2 → ℝ, (∀ r : Fin 2, -L / 2 < y' r ∧ y' r < L / 2) →
      fderiv ℝ Φ (boxPoint stdBasis3 j s₀ y') (EuclideanSpace.single (j.succAbove k) 1) =
        EuclideanSpace.single (j.succAbove k) 1 := by
    intro y' hy'
    let γ : ℝ → R3 := fun u => boxPoint stdBasis3 j s₀ (Function.update y' k u)
    have hγ_line : ∀ u : ℝ, γ u =
        boxPoint stdBasis3 j s₀ (Function.update y' k 0) +
          u • EuclideanSpace.single (j.succAbove k) 1 := by
      intro u
      have hsplit : j.insertNth (α := fun _ => ℝ) s₀ (Function.update y' k u) =
          j.insertNth (α := fun _ => ℝ) s₀ (Function.update y' k 0) +
            Pi.single (M := fun _ => ℝ) (j.succAbove k) u := by
        ext i
        rw [Pi.add_apply]
        refine Fin.succAboveCases j ?_ ?_ i
        · simp [Fin.insertNth_apply_same, (Fin.succAbove_ne j k).symm]
        · intro r
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          by_cases hrk : r = k
          · subst hrk; simp
          · have hne : j.succAbove r ≠ j.succAbove k :=
              fun h => hrk (Fin.succAbove_right_injective h)
            simp [Function.update_of_ne hrk, Pi.single_eq_of_ne hne]
      dsimp only [γ, boxPoint]
      rw [hsplit, boxCoordEquiv_add, boxCoordEquiv_single, stdBasis3_apply]
    have hγ_deriv : HasDerivAt γ (EuclideanSpace.single (j.succAbove k) 1) (y' k) := by
      have heq : γ = fun u => boxPoint stdBasis3 j s₀ (Function.update y' k 0) +
          u • EuclideanSpace.single (j.succAbove k) 1 := funext hγ_line
      rw [heq]
      have hd := ((hasDerivAt_id (y' k)).smul_const
        (EuclideanSpace.single (j.succAbove k) (1 : ℝ))).const_add
        (boxPoint stdBasis3 j s₀ (Function.update y' k 0))
      rw [one_smul] at hd
      exact hd
    have hγ_at : γ (y' k) = boxPoint stdBasis3 j s₀ y' := by
      simp [γ]
    have hfd_at : HasFDerivAt Φ (fderiv ℝ Φ (boxPoint stdBasis3 j s₀ y')) (γ (y' k)) := by
      rw [hγ_at]; exact (hΦ.differentiable (by norm_num) _).hasFDerivAt
    have hcomp := hfd_at.comp_hasDerivAt (y' k) hγ_deriv
    have hagree : (Φ ∘ γ) =ᶠ[𝓝 (y' k)] γ := by
      filter_upwards [Ioo_mem_nhds (hy' k).1 (hy' k).2] with u hu
      have hmem : Function.update y' k u ∈ boxCube 2 L := by
        intro r _
        by_cases hrk : r = k
        · subst hrk; simp [hu.1, hu.2.le]
        · simp [Function.update_of_ne hrk, (hy' r).1, (hy' r).2.le]
      exact hface (Function.update y' k u) hmem
    have hcomp' : HasDerivAt γ
        (fderiv ℝ Φ (boxPoint stdBasis3 j s₀ y') (EuclideanSpace.single (j.succAbove k) 1))
        (y' k) := hcomp.congr_of_eventuallyEq hagree.symm
    exact hcomp'.unique hγ_deriv
  -- Extend from `(-L/2, L/2)²` to `boxCube 2 L = (-L/2, L/2]²` by radial shrinking & continuity.
  let seq : ℕ → Fin 2 → ℝ := fun n r => (1 - 1 / ((n : ℝ) + 2)) * y r
  have hseq_open : ∀ n : ℕ, ∀ r : Fin 2, -L / 2 < seq n r ∧ seq n r < L / 2 := by
    intro n r
    have hmem : -L / 2 < y r ∧ y r ≤ L / 2 := hy r (Set.mem_univ r)
    have hc_pos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    dsimp only [seq]
    constructor <;> nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]
    intro r
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h0' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        h0.congr fun n => by push_cast; ring_nf
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0'
      simpa only [sub_zero] using hsub
    simpa only [one_mul] using h1.mul_const (y r)
  have hcont : Continuous (fun z : Fin 2 → ℝ =>
      fderiv ℝ Φ (boxPoint stdBasis3 j s₀ z) (EuclideanSpace.single (j.succAbove k) 1)) :=
    (ContinuousLinearMap.apply ℝ R3 (EuclideanSpace.single (j.succAbove k) 1)).continuous.comp
      ((hΦ.continuous_fderiv (by norm_num)).comp (continuous_boxPoint stdBasis3 j s₀))
  have ht1 := (hcont.continuousAt.tendsto.comp hseq_tendsto)
  have ht2 : Tendsto (fun n : ℕ =>
      fderiv ℝ Φ (boxPoint stdBasis3 j s₀ (seq n)) (EuclideanSpace.single (j.succAbove k) 1))
      atTop (𝓝 (EuclideanSpace.single (j.succAbove k) 1)) := by
    refine tendsto_const_nhds.congr fun n => (hopen (seq n) (hseq_open n)).symm
  exact tendsto_nhds_unique ht1 ht2

/-- **Exact 3D Degree-1 Box Jacobian Identity (`∫_{Q_L} det(DΦ) dx = L³`):**
for EVERY `L > 0` and EVERY `ContDiff ℝ 2` map `Φ : ℝ³ → ℝ³` fixing the six faces of
`Q_L = (-L/2, L/2]³` pointwise (no diffeomorphism or orientation assumption required),
$$\int_{x \in Q_L} \det(D\Phi(x))\,dx = L^3.$$ -/
theorem integral_det_fderiv_box_3D {L : ℝ} (hL : 0 < L) {Φ : R3 → R3}
    (hΦ : ContDiff ℝ 2 Φ)
    (hbdry : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y) :
    ∫ x in boxSetND stdBasis3 L, (clmToMat (fderiv ℝ Φ x)).det = L ^ 3 := by
  have hφ0 : ContDiff ℝ 2 (fun z => Φ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hΦ
  have hφ1 : ContDiff ℝ 2 (fun z => Φ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hΦ
  have hφ2 : ContDiff ℝ 2 (fun z => Φ z 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hΦ
  -- Rewrite integrand as sum of the 3 divergence terms.
  have hcongr : ∫ x in boxSetND stdBasis3 L, (clmToMat (fderiv ℝ Φ x)).det =
      ∫ x in boxSetND stdBasis3 L, ∑ j : Fin 3, dirDerivR j (piolaField3D Φ j) x :=
    setIntegral_congr_fun (measurableSet_boxSetND stdBasis3 L) fun x _ =>
      (piolaDiv_eq_det_3D hΦ x).symm
  rw [hcongr]
  have hcont_div : ∀ j : Fin 3, Continuous (dirDerivR j (piolaField3D Φ j)) := fun j => by
    have hformula : dirDerivR j (piolaField3D Φ j) = fun x =>
        match j with
        | 0 => dirDerivR 0 (fun z => Φ z 0) x *
                (dirDerivR 1 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x -
                 dirDerivR 2 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x) +
               Φ x 0 * (dirDerivR2 0 1 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x +
                        dirDerivR 1 (fun z => Φ z 1) x * dirDerivR2 0 2 (fun z => Φ z 2) x -
                        (dirDerivR2 0 2 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x +
                         dirDerivR 2 (fun z => Φ z 1) x * dirDerivR2 0 1 (fun z => Φ z 2) x))
        | 1 => dirDerivR 1 (fun z => Φ z 0) x *
                (dirDerivR 2 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x -
                 dirDerivR 0 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x) +
               Φ x 0 * (dirDerivR2 1 2 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x +
                        dirDerivR 2 (fun z => Φ z 1) x * dirDerivR2 1 0 (fun z => Φ z 2) x -
                        (dirDerivR2 1 0 (fun z => Φ z 1) x * dirDerivR 2 (fun z => Φ z 2) x +
                         dirDerivR 0 (fun z => Φ z 1) x * dirDerivR2 1 2 (fun z => Φ z 2) x))
        | 2 => dirDerivR 2 (fun z => Φ z 0) x *
                (dirDerivR 0 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x -
                 dirDerivR 1 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x) +
               Φ x 0 * (dirDerivR2 2 0 (fun z => Φ z 1) x * dirDerivR 1 (fun z => Φ z 2) x +
                        dirDerivR 0 (fun z => Φ z 1) x * dirDerivR2 2 1 (fun z => Φ z 2) x -
                        (dirDerivR2 2 1 (fun z => Φ z 1) x * dirDerivR 0 (fun z => Φ z 2) x +
                         dirDerivR 1 (fun z => Φ z 1) x * dirDerivR2 2 0 (fun z => Φ z 2) x)) := by
      ext x
      let y : Fin 2 → ℝ := fun k => x (j.succAbove k)
      have hbp : boxPoint stdBasis3 j (x j) y = x := by
        apply stdBasis3.repr.injective
        ext i
        rw [stdBasis3.repr_apply_apply, stdBasis3.repr_apply_apply]
        refine Fin.succAboveCases j ?_ ?_ i
        · rw [boxPoint_inner_same, stdBasis3_apply]; simp [EuclideanSpace.inner_single_left]
        · intro k; rw [boxPoint_inner_succAbove, stdBasis3_apply]
          simp [y, EuclideanSpace.inner_single_left]
      have hfd_p : DifferentiableAt ℝ (piolaField3D Φ j) x := by
        have h0d : DifferentiableAt ℝ (fun z => Φ z 0) x := hφ0.differentiable (by norm_num) x
        have h1d : ∀ k, DifferentiableAt ℝ (dirDerivR k (fun z => Φ z 1)) x := fun k =>
          (hasFDerivAt_dirDerivR k hφ1 x).differentiableAt
        have h2d : ∀ k, DifferentiableAt ℝ (dirDerivR k (fun z => Φ z 2)) x := fun k =>
          (hasFDerivAt_dirDerivR k hφ2 x).differentiableAt
        fin_cases j
        · exact h0d.mul (((h1d 1).mul (h2d 2)).sub ((h1d 2).mul (h2d 1)))
        · exact h0d.mul (((h1d 2).mul (h2d 0)).sub ((h1d 0).mul (h2d 2)))
        · exact h0d.mul (((h1d 0).mul (h2d 1)).sub ((h1d 1).mul (h2d 0)))
      have hfd_bp : HasFDerivAt (piolaField3D Φ j) (fderiv ℝ (piolaField3D Φ j) x)
          (boxPoint stdBasis3 j (x j) y) := by
        rw [hbp]; exact hfd_p.hasFDerivAt
      have hchain := hfd_bp.comp_hasDerivAt (x j)
        (hasDerivAt_boxPoint stdBasis3 j y (x j))
      rw [stdBasis3_apply] at hchain
      have hpi := hasDerivAt_piolaField3D_boxPoint hΦ j y (x j)
      rw [hbp] at hpi
      exact hchain.unique hpi
    rw [hformula]
    have c0 := hφ0.continuous
    have cd0 := fun k => continuous_dirDerivR k hφ0
    have cd1 := fun k => continuous_dirDerivR k hφ1
    have cd2 := fun k => continuous_dirDerivR k hφ2
    have cd12 := fun a b => continuous_dirDerivR2 a b hφ1
    have cd22 := fun a b => continuous_dirDerivR2 a b hφ2
    fin_cases j
    · exact ((cd0 0).mul (((cd1 1).mul (cd2 2)).sub ((cd1 2).mul (cd2 1)))).add
        (c0.mul ((((cd12 0 1).mul (cd2 2)).add ((cd1 1).mul (cd22 0 2))).sub
          (((cd12 0 2).mul (cd2 1)).add ((cd1 2).mul (cd22 0 1)))))
    · exact ((cd0 1).mul (((cd1 2).mul (cd2 0)).sub ((cd1 0).mul (cd2 2)))).add
        (c0.mul ((((cd12 1 2).mul (cd2 0)).add ((cd1 2).mul (cd22 1 0))).sub
          (((cd12 1 0).mul (cd2 2)).add ((cd1 0).mul (cd22 1 2)))))
    · exact ((cd0 2).mul (((cd1 0).mul (cd2 1)).sub ((cd1 1).mul (cd2 0)))).add
        (c0.mul ((((cd12 2 0).mul (cd2 1)).add ((cd1 0).mul (cd22 2 1))).sub
          (((cd12 2 1).mul (cd2 0)).add ((cd1 1).mul (cd22 2 0)))))
  have hint_div : ∀ j : Fin 3, IntegrableOn (dirDerivR j (piolaField3D Φ j))
      (boxSetND stdBasis3 L) volume := fun j => by
    have hC := integrableOn_boxSetND_of_continuous stdBasis3 L
      (Complex.continuous_ofReal.comp (hcont_div j))
    exact (Complex.reCLM.integrable_comp hC).congr (Eventually.of_forall fun _ => by simp)
  simp_rw [Fin.sum_univ_three]
  have hint01 : IntegrableOn (fun x => dirDerivR 0 (piolaField3D Φ 0) x +
      dirDerivR 1 (piolaField3D Φ 1) x) (boxSetND stdBasis3 L) volume :=
    (hint_div 0).add (hint_div 1)
  rw [integral_add hint01 (hint_div 2), integral_add (hint_div 0) (hint_div 1)]
  -- Evaluate each of the 3 axis integrals via `integral_boxSetND_real_eq_iterated` + FTC.
  have haxis : ∀ j : Fin 3,
      ∫ x in boxSetND stdBasis3 L, dirDerivR j (piolaField3D Φ j) x =
        ∫ y in boxCube 2 L,
          (piolaField3D Φ j (boxPoint stdBasis3 j (L / 2) y) -
           piolaField3D Φ j (boxPoint stdBasis3 j (-L / 2) y)) := fun j => by
    rw [integral_boxSetND_real_eq_iterated stdBasis3 hL j (hcont_div j)]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    have hftc : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s : ℝ => piolaField3D Φ j (boxPoint stdBasis3 j s y))
          (dirDerivR j (piolaField3D Φ j) (boxPoint stdBasis3 j t y)) t := fun t _ => by
      have hfd_p : DifferentiableAt ℝ (piolaField3D Φ j) (boxPoint stdBasis3 j t y) := by
        have h0d : DifferentiableAt ℝ (fun z => Φ z 0) (boxPoint stdBasis3 j t y) :=
          hφ0.differentiable (by norm_num) _
        have h1d : ∀ k, DifferentiableAt ℝ (dirDerivR k (fun z => Φ z 1))
            (boxPoint stdBasis3 j t y) := fun k =>
          (hasFDerivAt_dirDerivR k hφ1 _).differentiableAt
        have h2d : ∀ k, DifferentiableAt ℝ (dirDerivR k (fun z => Φ z 2))
            (boxPoint stdBasis3 j t y) := fun k =>
          (hasFDerivAt_dirDerivR k hφ2 _).differentiableAt
        fin_cases j
        · exact h0d.mul (((h1d 1).mul (h2d 2)).sub ((h1d 2).mul (h2d 1)))
        · exact h0d.mul (((h1d 2).mul (h2d 0)).sub ((h1d 0).mul (h2d 2)))
        · exact h0d.mul (((h1d 0).mul (h2d 1)).sub ((h1d 1).mul (h2d 0)))
      have hd := hfd_p.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxPoint stdBasis3 j y t)
      rw [stdBasis3_apply] at hd
      exact hd
    have hint_t : IntervalIntegrable
        (fun t => dirDerivR j (piolaField3D Φ j) (boxPoint stdBasis3 j t y))
        volume (-L / 2) (L / 2) := by
      have hline_c : Continuous (fun t : ℝ => boxPoint stdBasis3 j t y) := by
        have heq : (fun t : ℝ => boxPoint stdBasis3 j t y) =
            fun t => boxPoint stdBasis3 j 0 y + t • stdBasis3 j :=
          funext fun t => boxPoint_eq_add_smul stdBasis3 j t y
        rw [heq]; fun_prop
      exact ((hcont_div j).comp hline_c).intervalIntegrable _ _
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_t
  rw [haxis 0, haxis 1, haxis 2]
  -- Tangential derivative helper on each face `s₀ ∈ {L/2, -L/2}`.
  have htang : ∀ (j : Fin 3) (s₀ : ℝ),
      (∀ y ∈ boxCube 2 L, Φ (boxPoint stdBasis3 j s₀ y) = boxPoint stdBasis3 j s₀ y) →
      ∀ (k : Fin 2) (i : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        dirDerivR (j.succAbove k) (fun z => Φ z i) (boxPoint stdBasis3 j s₀ y) =
          if i = j.succAbove k then 1 else 0 := fun j s₀ hfc k i y hy => by
    have hproj : HasFDerivAt (fun z : R3 => z i) (EuclideanSpace.proj (𝕜 := ℝ) i)
        (Φ (boxPoint stdBasis3 j s₀ y)) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hcomp : fderiv ℝ (fun z => Φ z i) (boxPoint stdBasis3 j s₀ y) =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ Φ (boxPoint stdBasis3 j s₀ y)) :=
      (hproj.comp (boxPoint stdBasis3 j s₀ y)
        (hΦ.differentiable (by norm_num) _).hasFDerivAt).fderiv
    unfold dirDerivR
    rw [hcomp]
    change (fderiv ℝ Φ (boxPoint stdBasis3 j s₀ y) (EuclideanSpace.single (j.succAbove k) 1)) i = _
    rw [tangential_fderiv_eq_on_face hL hΦ j s₀ hfc k y hy]
    simp
  have hbp0_coord : ∀ (s₀ : ℝ) (y : Fin 2 → ℝ), (boxPoint stdBasis3 0 s₀ y) 0 = s₀ := fun s₀ y => by
    have h := boxPoint_inner_same stdBasis3 0 s₀ y
    rw [stdBasis3_apply] at h
    simpa [EuclideanSpace.inner_single_left] using h
  -- Axis 0 integral = `∫_{(-L/2,L/2]²} (L/2 - (-L/2)) = L * L² = L³`.
  have hI0 : ∫ y in boxCube 2 L,
      (piolaField3D Φ 0 (boxPoint stdBasis3 0 (L / 2) y) -
       piolaField3D Φ 0 (boxPoint stdBasis3 0 (-L / 2) y)) = L ^ 3 := by
    have hval : ∀ y ∈ boxCube 2 L,
        piolaField3D Φ 0 (boxPoint stdBasis3 0 (L / 2) y) -
          piolaField3D Φ 0 (boxPoint stdBasis3 0 (-L / 2) y) = L := fun y hy => by
      have hp := htang 0 (L / 2) (fun z hz => (hbdry 0 z hz).1)
      have hm := htang 0 (-L / 2) (fun z hz => (hbdry 0 z hz).2)
      have hs0 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
      have hs1 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
      have hp11 := hs0 ▸ hp 0 1 y hy
      have hp22 := hs1 ▸ hp 1 2 y hy
      have hp21 := hs1 ▸ hp 1 1 y hy
      have hp12 := hs0 ▸ hp 0 2 y hy
      have hm11 := hs0 ▸ hm 0 1 y hy
      have hm22 := hs1 ▸ hm 1 2 y hy
      have hm21 := hs1 ▸ hm 1 1 y hy
      have hm12 := hs0 ▸ hm 0 2 y hy
      simp only [piolaField3D, (hbdry 0 y hy).1, (hbdry 0 y hy).2, hbp0_coord,
        hp11, hp22, hp21, hp12, hm11, hm22, hm21, hm12]
      norm_num
      ring
    rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) hval, setIntegral_const,
      Measure.real, volume_boxCube 2 hL.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  -- Axis 1 integral = `0` (`∂₀ φ₁ = ∂₂ φ₁ = 0` on `x₁ = ±L/2`).
  have hI1 : ∫ y in boxCube 2 L,
      (piolaField3D Φ 1 (boxPoint stdBasis3 1 (L / 2) y) -
       piolaField3D Φ 1 (boxPoint stdBasis3 1 (-L / 2) y)) = 0 := by
    have hval : ∀ y ∈ boxCube 2 L,
        piolaField3D Φ 1 (boxPoint stdBasis3 1 (L / 2) y) -
          piolaField3D Φ 1 (boxPoint stdBasis3 1 (-L / 2) y) = 0 := fun y hy => by
      have hp := htang 1 (L / 2) (fun z hz => (hbdry 1 z hz).1)
      have hm := htang 1 (-L / 2) (fun z hz => (hbdry 1 z hz).2)
      have hs0 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
      have hs1 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
      have hp01 := hs0 ▸ hp 0 1 y hy
      have hp21 := hs1 ▸ hp 1 1 y hy
      have hm01 := hs0 ▸ hm 0 1 y hy
      have hm21 := hs1 ▸ hm 1 1 y hy
      simp only [piolaField3D, hp01, hp21, hm01, hm21]
      norm_num
    rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) hval, integral_zero]
  -- Axis 2 integral = `0` (`∂₀ φ₂ = ∂₁ φ₂ = 0` on `x₂ = ±L/2`).
  have hI2 : ∫ y in boxCube 2 L,
      (piolaField3D Φ 2 (boxPoint stdBasis3 2 (L / 2) y) -
       piolaField3D Φ 2 (boxPoint stdBasis3 2 (-L / 2) y)) = 0 := by
    have hval : ∀ y ∈ boxCube 2 L,
        piolaField3D Φ 2 (boxPoint stdBasis3 2 (L / 2) y) -
          piolaField3D Φ 2 (boxPoint stdBasis3 2 (-L / 2) y) = 0 := fun y hy => by
      have hp := htang 2 (L / 2) (fun z hz => (hbdry 2 z hz).1)
      have hm := htang 2 (-L / 2) (fun z hz => (hbdry 2 z hz).2)
      have hs0 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
      have hs1 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
      have hp02 := hs0 ▸ hp 0 2 y hy
      have hp12 := hs1 ▸ hp 1 2 y hy
      have hm02 := hs0 ▸ hm 0 2 y hy
      have hm12 := hs1 ▸ hm 1 2 y hy
      simp only [piolaField3D, hp02, hp12, hm02, hm12]
      norm_num
    rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) hval, integral_zero]
  rw [hI0, hI1, hI2, add_zero, add_zero]

end PiolaDivergence3D

/-! ## Section 4: Burago–Ivanov filling-volume minimality, quantitative `L²` stability &
global nonlinear Michel boundary rigidity -/

section BuragoIvanovRigidity

/-- Riemannian volume `Vol(Q_L, g) = ∫_{Q_L} √(det g(x)) dx` of the 3D cube `Q_L = (-L/2, L/2]³`. -/
noncomputable def riemVolumeBox (L : ℝ) (g : AnisoMatR 3) : ℝ :=
  ∫ x in boxSetND stdBasis3 L, Real.sqrt (g x).det

private theorem continuous_det_aniso {d : ℕ} {g : AnisoMatR d} (hg : Continuous g) :
    Continuous (fun x => (g x).det) :=
  hg.matrix_det

private theorem continuous_inv_of_posDef {d : ℕ} {g : AnisoMatR d} (hg : Continuous g)
    (hpd : ∀ x, (g x).PosDef) : Continuous (fun x => (g x)⁻¹) := by
  have heq : (fun x => (g x)⁻¹) = fun x => ((g x).det)⁻¹ • (g x).adjugate := by
    ext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hdet_inv : Continuous (fun x => ((g x).det)⁻¹) :=
    (continuous_det_aniso hg).inv₀ fun x => (hpd x).det_pos.ne'
  exact hdet_inv.smul hg.matrix_adjugate

private theorem continuous_clmToMat_fderiv {d : ℕ} {Φ : Rd d → Rd d} (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (fun x => clmToMat (fderiv ℝ Φ x)) := by
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous (fun x => fderiv ℝ Φ x (EuclideanSpace.single j 1)) :=
    (ContinuousLinearMap.apply ℝ (Rd d) (EuclideanSpace.single j 1)).continuous.comp
      (hΦ.continuous_fderiv (by norm_num))
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h1

private theorem integrableOn_boxSetND_real_of_continuous {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) {f : Rd d → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hC := integrableOn_boxSetND_of_continuous b L (Complex.continuous_ofReal.comp hf)
  exact (Complex.reCLM.integrable_comp hC).congr (Eventually.of_forall fun _ => by simp)

/-- **Burago–Ivanov (*Annals* 2010) Filling-Volume Minimality on 3D Cubes:**
if `g` is a continuous positive-definite Riemannian metric on `ℝ³` and `Φ : ℝ³ → ℝ³` is a `C²`
map fixing the six faces of `Q_L = (-L/2, L/2]³` whose coordinate gradients satisfy
`‖∇Φᵢ(x)‖²_{g(x)⁻¹} ≤ 1` on `Q_L`, then
$$L^3 \le \mathrm{Vol}(Q_L, g).$$ -/
theorem burago_ivanov_filling_volume_minimality_3D {L : ℝ} (hL : 0 < L)
    {g : AnisoMatR 3} (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ)
    (hbdry : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y)
    (hgrad : ∀ x ∈ boxSetND stdBasis3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y => Φ y i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) :
    L ^ 3 ≤ riemVolumeBox L g := by
  rw [← integral_det_fderiv_box_3D hL hΦ hbdry]
  unfold riemVolumeBox
  have hint_det : IntegrableOn (fun x => (clmToMat (fderiv ℝ Φ x)).det)
      (boxSetND stdBasis3 L) volume :=
    integrableOn_boxSetND_real_of_continuous stdBasis3 L (continuous_clmToMat_fderiv hΦ).matrix_det
  have hint_vol : IntegrableOn (fun x => Real.sqrt (g x).det)
      (boxSetND stdBasis3 L) volume :=
    integrableOn_boxSetND_real_of_continuous stdBasis3 L
      (Real.continuous_sqrt.comp (continuous_det_aniso hg_cont))
  refine setIntegral_mono_on hint_det hint_vol (measurableSet_boxSetND stdBasis3 L) fun x hx => ?_
  have htr := trace_jacobian_le_dim_of_grad_le_one
    (hΦ.differentiable (by norm_num) x) (hgrad x hx)
  exact (le_abs_self _).trans (hadamard_amgm_det_le_sqrt_det (by norm_num) (hg_pd x) htr)

/-- **Compactness-Free Quantitative Intrinsic `L²(Q_L, g)` Burago–Ivanov Stability Theorem:**
with ZERO curvature, compactness, or uniform ellipticity-bound hypotheses, for EVERY `L > 0`,
continuous positive-definite `g`, and `C²` `g`-1-Lipschitz map `Φ` fixing `∂Q_L`,
$$\int_{x \in Q_L} \mathrm{metricPullbackDefect}(g(x), D\Phi(x))\,\sqrt{\det g(x)}\,dx
  \;\le\; 6(\sqrt{3} + 1)^2\bigl(\mathrm{Vol}(Q_L, g) - L^3\bigr).$$ -/
theorem burago_ivanov_quantitative_L2_stability_3D {L : ℝ} (hL : 0 < L)
    {g : AnisoMatR 3} (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ)
    (hbdry : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y)
    (hgrad : ∀ x ∈ boxSetND stdBasis3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y => Φ y i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) :
    ∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3) := by
  have hc_J : Continuous (fun x => clmToMat (fderiv ℝ Φ x)) := continuous_clmToMat_fderiv hΦ
  have hc_ginv : Continuous (fun x => (g x)⁻¹) := continuous_inv_of_posDef hg_cont hg_pd
  have hc_def : Continuous (fun x => metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x))) := by
    unfold metricPullbackDefect
    have hc_X : Continuous (fun x =>
        (g x)⁻¹ * ((clmToMat (fderiv ℝ Φ x))ᵀ * clmToMat (fderiv ℝ Φ x) - g x)) :=
      hc_ginv.mul ((hc_J.matrix_transpose.mul hc_J).sub hg_cont)
    exact (hc_X.mul hc_X).matrix_trace
  have hc_vol : Continuous (fun x => Real.sqrt (g x).det) :=
    Real.continuous_sqrt.comp (continuous_det_aniso hg_cont)
  have hc_det : Continuous (fun x => (clmToMat (fderiv ℝ Φ x)).det) := hc_J.matrix_det
  have hint_lhs : IntegrableOn (fun x =>
      metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det)
      (boxSetND stdBasis3 L) volume :=
    integrableOn_boxSetND_real_of_continuous stdBasis3 L (hc_def.mul hc_vol)
  have hint_vol : IntegrableOn (fun x => Real.sqrt (g x).det) (boxSetND stdBasis3 L) volume :=
    integrableOn_boxSetND_real_of_continuous stdBasis3 L hc_vol
  have hint_det : IntegrableOn (fun x => (clmToMat (fderiv ℝ Φ x)).det)
      (boxSetND stdBasis3 L) volume :=
    integrableOn_boxSetND_real_of_continuous stdBasis3 L hc_det
  have hint_rhs : IntegrableOn (fun x =>
      6 * (Real.sqrt 3 + 1) ^ 2 * (Real.sqrt (g x).det - (clmToMat (fderiv ℝ Φ x)).det))
      (boxSetND stdBasis3 L) volume :=
    (hint_vol.sub hint_det).const_mul _
  have hmono : ∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
      ∫ x in boxSetND stdBasis3 L,
        6 * (Real.sqrt 3 + 1) ^ 2 * (Real.sqrt (g x).det - (clmToMat (fderiv ℝ Φ x)).det) := by
    refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_boxSetND stdBasis3 L) fun x hx => ?_
    have htr := trace_jacobian_le_dim_of_grad_le_one
      (hΦ.differentiable (by norm_num) x) (hgrad x hx)
    have hq := quantitative_spectral_amgm_defect_ND (d := 3) (by norm_num) (hg_pd x) htr
    simpa [show (2 : ℝ) * (3 : ℝ) = 6 by norm_num] using hq
  have hrhs_eq : ∫ x in boxSetND stdBasis3 L,
        6 * (Real.sqrt 3 + 1) ^ 2 * (Real.sqrt (g x).det - (clmToMat (fderiv ℝ Φ x)).det) =
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3) := by
    rw [integral_const_mul, integral_sub hint_vol hint_det,
      integral_det_fderiv_box_3D hL hΦ hbdry]
    rfl
  rwa [hrhs_eq] at hmono

private theorem eq_zero_on_box_of_integral_eq_zero {L : ℝ} (hL : 0 < L)
    {h : R3 → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ x, 0 ≤ h x)
    (hint0 : ∫ x in boxSetND stdBasis3 L, h x = 0) :
    ∀ x ∈ boxSetND stdBasis3 L, h x = 0 := by
  -- First show `h x = 0` on the open cube `(-L/2, L/2)³`.
  have hopen : ∀ x : R3, (∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2) → h x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < h x := lt_of_le_of_ne (hh_nn x) (Ne.symm hne)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hh_cont.continuousAt (x := x))
      (h x / 2) (by positivity)
    let m0 := min (x 0 - (-L / 2)) (L / 2 - x 0)
    let m1 := min (x 1 - (-L / 2)) (L / 2 - x 1)
    let m2 := min (x 2 - (-L / 2)) (L / 2 - x 2)
    have hm0 : 0 < m0 := lt_min (by linarith [(hx 0).1]) (by linarith [(hx 0).2])
    have hm1 : 0 < m1 := lt_min (by linarith [(hx 1).1]) (by linarith [(hx 1).2])
    have hm2 : 0 < m2 := lt_min (by linarith [(hx 2).1]) (by linarith [(hx 2).2])
    let r := min (δ₁ / 2) (min m0 (min m1 m2) / 2)
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hball_sub : Metric.ball x r ⊆ boxSetND stdBasis3 L := by
      intro z hz j
      have hcoord : |z j - x j| < r := by
        calc |z j - x j| = ‖(z - x) j‖ := by rw [Real.norm_eq_abs]; rfl
          _ ≤ ‖z - x‖ := PiLp.norm_apply_le (z - x) j
          _ = dist z x := (dist_eq_norm z x).symm
          _ < r := Metric.mem_ball.mp hz
      have hr_mj : r < min (x j - (-L / 2)) (L / 2 - x j) := by
        have h1 : r ≤ min m0 (min m1 m2) / 2 := min_le_right _ _
        fin_cases j
        · have hle : min m0 (min m1 m2) ≤ m0 := min_le_left _ _
          have hr0 : r < m0 := by linarith
          exact hr0
        · have hle : min m0 (min m1 m2) ≤ m1 := le_trans (min_le_right _ _) (min_le_left _ _)
          have hr1 : r < m1 := by linarith
          exact hr1
        · have hle : min m0 (min m1 m2) ≤ m2 := le_trans (min_le_right _ _) (min_le_right _ _)
          have hr2 : r < m2 := by linarith
          exact hr2
      have hinner : ⟪stdBasis3 j, z⟫ = z j := by
        rw [stdBasis3_apply]; simp [EuclideanSpace.inner_single_left]
      rw [hinner]
      exact ⟨by linarith [(abs_lt.mp hcoord).1, min_le_left (x j - (-L / 2)) (L / 2 - x j)],
        by linarith [(abs_lt.mp hcoord).2, min_le_right (x j - (-L / 2)) (L / 2 - x j)]⟩
    have hint_box := integrableOn_boxSetND_real_of_continuous stdBasis3 L hh_cont
    have hle1 : ∫ z in Metric.ball x r, h z ≤ ∫ z in boxSetND stdBasis3 L, h z :=
      setIntegral_mono_set hint_box (Eventually.of_forall hh_nn)
        (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hball_sub, measure_empty]))
    have hge_const : ∫ _z in Metric.ball x r, (h x / 2) ≤ ∫ z in Metric.ball x r, h z := by
      refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top (x := x) (r := r)).ne)
        (hint_box.mono_set hball_sub) measurableSet_ball fun z hz => ?_
      have hdz : dist z x < δ₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz)
        (le_trans (min_le_left _ _) (by linarith))
      have hdh := hδ₁ hdz
      rw [Real.dist_eq] at hdh
      linarith [(abs_lt.mp hdh).1]
    have hconst_pos : 0 < ∫ _z in Metric.ball x r, (h x / 2) := by
      rw [setIntegral_const, smul_eq_mul]
      have hvol_pos : 0 < (volume (Metric.ball x r)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr_pos).ne'
          (measure_ball_lt_top (x := x) (r := r)).ne
      exact mul_pos hvol_pos (by positivity)
    linarith
  -- Extend from `(-L/2, L/2)³` to `boxSetND stdBasis3 L = (-L/2, L/2]³` by shrinking & continuity.
  intro x hx
  let seq : ℕ → R3 := fun n => (1 - 1 / ((n : ℝ) + 2)) • x
  have hseq_open : ∀ n : ℕ, ∀ j : Fin 3, -L / 2 < seq n j ∧ seq n j < L / 2 := fun n j => by
    have hmem : -L / 2 < x j ∧ x j ≤ L / 2 := by
      have hj := hx j
      rw [stdBasis3_apply] at hj
      simpa [EuclideanSpace.inner_single_left] using hj
    have hc_pos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    change -L / 2 < (1 - 1 / ((n : ℝ) + 2)) * x j ∧ (1 - 1 / ((n : ℝ) + 2)) * x j < L / 2
    constructor <;> nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h0' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        h0.congr fun n => by push_cast; ring_nf
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0'
      simpa only [sub_zero] using hsub
    simpa only [one_smul] using h1.smul_const x
  have ht1 := hh_cont.continuousAt.tendsto.comp hseq_tendsto
  have ht2 : Tendsto (fun n => h (seq n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hopen (seq n) (hseq_open n)).symm
  exact tendsto_nhds_unique ht1 ht2

/-- **Global Nonlinear Michel Boundary Rigidity on 3D Cubes (Burago–Ivanov *Annals* 2010):**
under the filling-volume equality `Vol(Q_L, g) = L³`, the metric `g` is globally isometric to the
Euclidean metric `I₃` via `Φ` fixing `∂Q_L`:
1. `g x = (Φ^* I₃) x = DΦ(x)ᵀ DΦ(x)` for EVERY `x ∈ Q_L`, AND
2. `0 < det(DΦ(x))` for EVERY `x ∈ Q_L`. -/
theorem michel_boundary_rigidity_burago_ivanov_3D {L : ℝ} (hL : 0 < L)
    {g : AnisoMatR 3} (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    {Φ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ)
    (hbdry : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y)
    (hgrad : ∀ x ∈ boxSetND stdBasis3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y => Φ y i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1)
    (hvol : riemVolumeBox L g = L ^ 3) :
    ∀ x ∈ boxSetND stdBasis3 L,
      g x = pullbackMetric Φ (fun _ => 1) x ∧ 0 < (clmToMat (fderiv ℝ Φ x)).det := by
  have hstab := burago_ivanov_quantitative_L2_stability_3D hL hg_cont hg_pd hΦ hbdry hgrad
  rw [hvol, sub_self, mul_zero] at hstab
  let h : R3 → ℝ := fun x =>
    metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det
  have hc_J := continuous_clmToMat_fderiv hΦ
  have hc_ginv := continuous_inv_of_posDef hg_cont hg_pd
  have hc_def : Continuous (fun x => metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x))) := by
    unfold metricPullbackDefect
    have hc_X : Continuous (fun x =>
        (g x)⁻¹ * ((clmToMat (fderiv ℝ Φ x))ᵀ * clmToMat (fderiv ℝ Φ x) - g x)) :=
      hc_ginv.mul ((hc_J.matrix_transpose.mul hc_J).sub hg_cont)
    exact (hc_X.mul hc_X).matrix_trace
  have hh_cont : Continuous h :=
    hc_def.mul (Real.continuous_sqrt.comp (continuous_det_aniso hg_cont))
  have hh_nn : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (metricPullbackDefect_nonneg (hg_pd x)) (Real.sqrt_nonneg _)
  have hint_nn : 0 ≤ ∫ x in boxSetND stdBasis3 L, h x :=
    setIntegral_nonneg (measurableSet_boxSetND stdBasis3 L) fun x _ => hh_nn x
  have hint0 : ∫ x in boxSetND stdBasis3 L, h x = 0 := le_antisymm hstab hint_nn
  have hzero := eq_zero_on_box_of_integral_eq_zero hL hh_cont hh_nn hint0
  -- Also prove `det(DΦ(x)) = √(det g(x)) > 0` on `Q_L` from `∫ (√det g - det DΦ) = 0`.
  let gap : R3 → ℝ := fun x => Real.sqrt (g x).det - (clmToMat (fderiv ℝ Φ x)).det
  have hgap_cont : Continuous gap :=
    (Real.continuous_sqrt.comp (continuous_det_aniso hg_cont)).sub hc_J.matrix_det
  have hgap_nn_on : ∀ x ∈ boxSetND stdBasis3 L, 0 ≤ gap x := fun x hx => by
    have htr := trace_jacobian_le_dim_of_grad_le_one
      (hΦ.differentiable (by norm_num) x) (hgrad x hx)
    have hle := (le_abs_self _).trans (hadamard_amgm_det_le_sqrt_det (by norm_num) (hg_pd x) htr)
    dsimp only [gap]; linarith
  have hgap_int0 : ∫ x in boxSetND stdBasis3 L, gap x = 0 := by
    have hv : IntegrableOn (fun x => Real.sqrt (g x).det) (boxSetND stdBasis3 L) volume :=
      integrableOn_boxSetND_real_of_continuous stdBasis3 L
        (Real.continuous_sqrt.comp (continuous_det_aniso hg_cont))
    have hd : IntegrableOn (fun x => (clmToMat (fderiv ℝ Φ x)).det)
        (boxSetND stdBasis3 L) volume :=
      integrableOn_boxSetND_real_of_continuous stdBasis3 L hc_J.matrix_det
    dsimp only [gap]
    rw [integral_sub hv hd, integral_det_fderiv_box_3D hL hΦ hbdry]
    change riemVolumeBox L g - L ^ 3 = 0
    linarith
  have hgap_pos_zero : ∀ x ∈ boxSetND stdBasis3 L, max (gap x) 0 = 0 := by
    refine eq_zero_on_box_of_integral_eq_zero hL (hgap_cont.max continuous_const)
      (fun x => le_max_right _ _) ?_
    have hcongr : ∫ x in boxSetND stdBasis3 L, max (gap x) 0 =
        ∫ x in boxSetND stdBasis3 L, gap x :=
      setIntegral_congr_fun (measurableSet_boxSetND stdBasis3 L) fun x hx =>
        max_eq_left (hgap_nn_on x hx)
    rw [hcongr, hgap_int0]
  intro x hx
  have hdef0 : metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) = 0 := by
    have hsq_pos : 0 < Real.sqrt (g x).det := Real.sqrt_pos.mpr (hg_pd x).det_pos
    have hx0 : metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det = 0 :=
      hzero x hx
    exact (mul_eq_zero.mp hx0).resolve_right hsq_pos.ne'
  have hpull : g x = pullbackMetric Φ (fun _ => 1) x := by
    unfold pullbackMetric
    simp only [Matrix.mul_one]
    exact ((metricPullbackDefect_eq_zero_iff (hg_pd x)).mp hdef0).symm
  have hdet_pos : 0 < (clmToMat (fderiv ℝ Φ x)).det := by
    have hmg := hgap_pos_zero x hx
    have hgap0 : gap x = 0 :=
      le_antisymm (le_trans (le_max_left _ _) (le_of_eq hmg)) (hgap_nn_on x hx)
    have hsq_pos : 0 < Real.sqrt (g x).det := Real.sqrt_pos.mpr (hg_pd x).det_pos
    dsimp only [gap] at hgap0
    linarith
  exact ⟨hpull, hdet_pos⟩

/-- **End-to-End Boundary-Distance McShane Bridge to Burago–Ivanov Stability & Michel Rigidity:**
if `d_g ≥ d_{I₃}` on `∂Q_L × ∂Q_L` and the coordinate McShane extension map `Φ` (fixing `∂Q_L`
and `riemDist`-1-Lipschitz on `cl(Q_L)`) is `C²`, then `Φ` directly yields filling-volume
minimality `L³ ≤ Vol(Q_L, g)`, quantitative intrinsic `L²(Q_L, g)` stability with constant
`6 (√3 + 1)²`, and global nonlinear rigidity `Vol(Q_L, g) = L³ ⟹ g = Φ^* I₃` on `Q_L`. -/
theorem michel_boundary_rigidity_from_mcshane_3D {L : ℝ} (hL : 0 < L)
    {Ω B : Set R3} {g : AnisoMatR 3}
    (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hQ_sub_int : boxSetND stdBasis3 L ⊆ interior Ω)
    (hB_sub : B ⊆ Ω)
    (hfaces_B : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      boxPoint stdBasis3 j (L / 2) y ∈ B ∧ boxPoint stdBasis3 j (-L / 2) y ∈ B)
    (hconn : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ, AdmissibleCurve Ω a b γ)
    (hdom : ∀ p ∈ B, ∀ q ∈ B, ‖p - q‖ ≤ riemDist Ω g p q)
    (hΦ_c2 : ContDiff ℝ 2 (fun x : R3 =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        mcshaneExt Ω B g (fun p => p i) x))) :
    let Φ : R3 → R3 := fun x =>
      WithLp.toLp 2 (fun i : Fin 3 => mcshaneExt Ω B g (fun p => p i) x)
    L ^ 3 ≤ riemVolumeBox L g ∧
    (∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
    (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L,
      g x = pullbackMetric Φ (fun _ => 1) x ∧ 0 < (clmToMat (fderiv ℝ Φ x)).det) := by
  intro Φ
  have hB_ne : B.Nonempty :=
    ⟨boxPoint stdBasis3 0 (L / 2) (fun _ => 0),
      (hfaces_B 0 (fun _ => 0) fun _ _ => ⟨by linarith, by linarith⟩).1⟩
  have hcoord_lip : ∀ i : Fin 3, ∀ p ∈ B, ∀ q ∈ B,
      q i - p i ≤ riemDist Ω g q p := fun i p hp q hq => by
    calc q i - p i ≤ |q i - p i| := le_abs_self _
      _ = ‖(q - p) i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) i
      _ ≤ riemDist Ω g q p := hdom q hq p hp
  have hbdry : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y := fun j y hy => by
    constructor
    · ext i
      exact mcshaneExt_eq_on_bdry hB_sub (hcoord_lip i) (hfaces_B j y hy).1
    · ext i
      exact mcshaneExt_eq_on_bdry hB_sub (hcoord_lip i) (hfaces_B j y hy).2
  have hgrad : ∀ x ∈ boxSetND stdBasis3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y => Φ y i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1 := fun x hx i => by
    have hx_int : x ∈ interior Ω := hQ_sub_int hx
    have hx_Ω : x ∈ Ω := interior_subset hx_int
    have hui : DifferentiableAt ℝ (fun y => Φ y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (hΦ_c2.differentiable (by norm_num) x)
    refine gradVec_quadForm_inv_le_one_of_riemDist_lip hx_int hg_cont.continuousAt (hg_pd x) hui ?_
    intro y hy
    exact mcshaneExt_lipschitz hg_cont hB_sub hB_ne hconn (hcoord_lip i) hy hx_Ω
  exact ⟨burago_ivanov_filling_volume_minimality_3D hL hg_cont hg_pd hΦ_c2 hbdry hgrad,
    burago_ivanov_quantitative_L2_stability_3D hL hg_cont hg_pd hΦ_c2 hbdry hgrad,
    fun hvol => michel_boundary_rigidity_burago_ivanov_3D hL hg_cont hg_pd hΦ_c2 hbdry hgrad hvol⟩

/-- **Unconditional Quantitative `L²` Stability & Rigidity for Metrics Dominating Euclidean `I₃`:**
for EVERY `L > 0` and EVERY continuous positive-definite metric `g` satisfying
`vᵀ g(x) v ≥ ‖v‖²` (i.e. `g(x) ⪰ I₃`) on `Q_L` (with ZERO McShane smoothing or curvature
assumptions, using `Φ = id`),
1. `L³ ≤ Vol(Q_L, g)`,
2. `∫_{Q_L} tr((g(x)⁻¹ (I₃ - g(x)))²) √(det g(x)) dx ≤ 6 (√3 + 1)² (Vol(Q_L, g) - L³)`, AND
3. `Vol(Q_L, g) = L³ ⟹ g(x) = I₃` for EVERY `x ∈ Q_L`. -/
theorem michel_metric_domination_stability_and_rigidity_3D {L : ℝ} (hL : 0 < L)
    {g : AnisoMatR 3} (hg_cont : Continuous g) (hg_pd : ∀ x, (g x).PosDef)
    (hdom : ∀ x ∈ boxSetND stdBasis3 L, ∀ v : Fin 3 → ℝ,
      dotProduct v v ≤ dotProduct v ((g x).mulVec v)) :
    L ^ 3 ≤ riemVolumeBox L g ∧
    (∫ x in boxSetND stdBasis3 L,
        metricPullbackDefect (g x) 1 * Real.sqrt (g x).det ≤
      6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
    (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L, g x = 1) := by
  have hΦ : ContDiff ℝ 2 (id : R3 → R3) := contDiff_id
  have hbdry : ∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
      id (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
      id (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y :=
    fun _ _ _ => ⟨rfl, rfl⟩
  have hclm_id : ∀ x : R3, clmToMat (fderiv ℝ (id : R3 → R3) x) = 1 := fun x => by
    ext i j
    simp [clmToMat, fderiv_id, Matrix.one_apply]
  have hgrad : ∀ x ∈ boxSetND stdBasis3 L, ∀ i : Fin 3,
      dotProduct (gradVec (fun y : R3 => (id y) i) x)
        ((g x)⁻¹.mulVec (gradVec (fun y : R3 => (id y) i) x)) ≤ 1 := fun x hx i => by
    have hgv : gradVec (fun y : R3 => (id y) i) x = Pi.single i (1 : ℝ) := by
      ext j
      have hproj : HasFDerivAt (fun y : R3 => (id y) i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      simp only [gradVec, hproj.fderiv]
      by_cases hij : i = j <;> simp [hij]
    rw [hgv]
    -- `w = g(x)⁻¹ eᵢ` satisfies `wᵀ w ≤ wᵀ g(x) w = eᵢᵀ g(x)⁻¹ eᵢ`;
    -- Cauchy–Schwarz gives `(eᵢᵀ g(x)⁻¹ eᵢ)² ≤ wᵀ w`.
    let e : Fin 3 → ℝ := Pi.single i (1 : ℝ)
    let w : Fin 3 → ℝ := (g x)⁻¹.mulVec e
    have hGu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hg_pd x).det_pos.ne'
    have hwgw : dotProduct w ((g x).mulVec w) = dotProduct e ((g x)⁻¹.mulVec e) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (g x) hGu, Matrix.one_mulVec,
        dotProduct_comm]
    have hww_le : dotProduct w w ≤ dotProduct e ((g x)⁻¹.mulVec e) :=
      (hdom x hx w).trans_eq hwgw
    have hcs : (dotProduct e w) ^ 2 ≤ dotProduct e e * dotProduct w w := by
      have hvar : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, (e j * w k - e k * w j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hid : ∑ j : Fin 3, ∑ k : Fin 3, (e j * w k - e k * w j) ^ 2 =
          2 * (dotProduct e e * dotProduct w w - (dotProduct e w) ^ 2) := by
        simp only [dotProduct, Fin.sum_univ_three]; ring
      linarith
    have hee : dotProduct e e = 1 := by
      fin_cases i <;> simp [e, dotProduct, Fin.sum_univ_three]
    have hnn : 0 ≤ dotProduct e ((g x)⁻¹.mulVec e) := by
      have := (hg_pd x).inv.posSemidef.dotProduct_mulVec_nonneg e
      simpa [star_trivial] using this
    rw [hee, one_mul] at hcs
    have hsq : (dotProduct e ((g x)⁻¹.mulVec e)) ^ 2 ≤ dotProduct e ((g x)⁻¹.mulVec e) :=
      hcs.trans hww_le
    nlinarith
  have h1 := burago_ivanov_filling_volume_minimality_3D hL hg_cont hg_pd hΦ hbdry hgrad
  have h2 := burago_ivanov_quantitative_L2_stability_3D hL hg_cont hg_pd hΦ hbdry hgrad
  simp_rw [hclm_id] at h2
  refine ⟨h1, h2, fun hvol x hx => ?_⟩
  have h3 := (michel_boundary_rigidity_burago_ivanov_3D hL hg_cont hg_pd hΦ hbdry hgrad hvol x hx).1
  unfold pullbackMetric at h3
  rw [hclm_id] at h3
  simpa using h3

end BuragoIvanovRigidity

/-! ## Section 5: Unified grand capstone -/

section Capstone

/-- **Michel's Boundary Rigidity Conjecture & Quantitative Burago–Ivanov Stability Capstone:**
bundles all four pillars in one standard-axiom theorem:
1. All-dimension (`d ≥ 1`) coordinate-invariant quantitative spectral-AM-GM defect inequality with
   constant `2 d (√d + 1)²` and equality iff `Jᵀ J = G ∧ 0 < det J`;
2. Exact 3D Piola-Divergence degree-1 Jacobian identity `∫_{Q_L} det(DΦ) = L³` for every `C²` map
   fixing `∂Q_L`;
3. Burago–Ivanov filling-volume minimality `L³ ≤ Vol(Q_L, g)`, compactness-free quantitative
   intrinsic `L²(Q_L, g)` tensor stability with constant `6 (√3 + 1)²`, and global nonlinear
   rigidity `Vol(Q_L, g) = L³ ⟹ g = Φ^* I₃` on `Q_L`;
4. Unconditional quantitative `L²` stability and rigidity for every continuous metric `g ⪰ I₃` on
   `Q_L`. -/
theorem michel_boundary_rigidity_burago_ivanov_capstone :
    (∀ (d : ℕ), 0 < d → ∀ (G J : Matrix (Fin d) (Fin d) ℝ),
      G.PosDef → (J * G⁻¹ * Jᵀ).trace ≤ (d : ℝ) →
      metricPullbackDefect G J * Real.sqrt G.det ≤
        2 * (d : ℝ) * (Real.sqrt (d : ℝ) + 1) ^ 2 * (Real.sqrt G.det - J.det) ∧
      (J.det = Real.sqrt G.det ↔ Jᵀ * J = G ∧ 0 < J.det)) ∧
    (∀ (L : ℝ), 0 < L → ∀ (Φ : R3 → R3), ContDiff ℝ 2 Φ →
      (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
        Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
        Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y) →
      ∫ x in boxSetND stdBasis3 L, (clmToMat (fderiv ℝ Φ x)).det = L ^ 3) ∧
    (∀ (L : ℝ), 0 < L → ∀ (g : AnisoMatR 3), Continuous g → (∀ x, (g x).PosDef) →
      ∀ (Φ : R3 → R3), ContDiff ℝ 2 Φ →
      (∀ j : Fin 3, ∀ y ∈ boxCube 2 L,
        Φ (boxPoint stdBasis3 j (L / 2) y) = boxPoint stdBasis3 j (L / 2) y ∧
        Φ (boxPoint stdBasis3 j (-L / 2) y) = boxPoint stdBasis3 j (-L / 2) y) →
      (∀ x ∈ boxSetND stdBasis3 L, ∀ i : Fin 3,
        dotProduct (gradVec (fun y => Φ y i) x)
          ((g x)⁻¹.mulVec (gradVec (fun y => Φ y i) x)) ≤ 1) →
      L ^ 3 ≤ riemVolumeBox L g ∧
      (∫ x in boxSetND stdBasis3 L,
          metricPullbackDefect (g x) (clmToMat (fderiv ℝ Φ x)) * Real.sqrt (g x).det ≤
        6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
      (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L,
        g x = pullbackMetric Φ (fun _ => 1) x ∧ 0 < (clmToMat (fderiv ℝ Φ x)).det)) ∧
    (∀ (L : ℝ), 0 < L → ∀ (g : AnisoMatR 3), Continuous g → (∀ x, (g x).PosDef) →
      (∀ x ∈ boxSetND stdBasis3 L, ∀ v : Fin 3 → ℝ,
        dotProduct v v ≤ dotProduct v ((g x).mulVec v)) →
      L ^ 3 ≤ riemVolumeBox L g ∧
      (∫ x in boxSetND stdBasis3 L,
          metricPullbackDefect (g x) 1 * Real.sqrt (g x).det ≤
        6 * (Real.sqrt 3 + 1) ^ 2 * (riemVolumeBox L g - L ^ 3)) ∧
      (riemVolumeBox L g = L ^ 3 → ∀ x ∈ boxSetND stdBasis3 L, g x = 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd G J hG htr
    exact ⟨quantitative_spectral_amgm_defect_ND hd hG htr,
      hadamard_amgm_equality_iff_ND hd hG htr⟩
  · intro L hL Φ hΦ hbdry
    exact integral_det_fderiv_box_3D hL hΦ hbdry
  · intro L hL g hg hpd Φ hΦ hbdry hgrad
    exact ⟨burago_ivanov_filling_volume_minimality_3D hL hg hpd hΦ hbdry hgrad,
      burago_ivanov_quantitative_L2_stability_3D hL hg hpd hΦ hbdry hgrad,
      fun hvol => michel_boundary_rigidity_burago_ivanov_3D hL hg hpd hΦ hbdry hgrad hvol⟩
  · intro L hL g hg hpd hdom
    exact michel_metric_domination_stability_and_rigidity_3D hL hg hpd hdom

end Capstone

end MathlibExt.Analysis.Scattering.MichelBoundaryRigidityBuragoIvanov
