/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Symmetric unit spheres and translations (Yi's eq. (10))

The linear-algebra core of the last step of Yi's proof of Theorem 1 (arXiv 2612.02842, §3.4).
If a linear map `A` sends the unit sphere of one homogeneous gauge onto the unit sphere of another
translated by `c`, then `c = 0` and `A` is an isometry of the gauges.

* `eq_zero_of_image_add_eq`: a bounded nonempty set preserved by translation by `c` forces `c = 0`.
* `cosphere_translate_eq_zero`, `gauge_map_eq_of_cosphere`: Yi's argument (both sides centrally
  symmetric, the composition of the two symmetries is the translation by `2c`).

Mathlib-only.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Calculus.CosphereTranslate

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A nonempty bounded set preserved by the translation by `c` forces `c = 0`. -/
theorem eq_zero_of_image_add_eq {S : Set F} (hne : S.Nonempty) {K : ℝ}
    (hK : ∀ β ∈ S, ‖β‖ ≤ K) {c : F} (h : (fun β => β + c) '' S = S) : c = 0 := by
  obtain ⟨s, hs⟩ := hne
  have hn : ∀ n : ℕ, s + (n : ℝ) • c ∈ S := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      have : s + (n : ℝ) • c + c ∈ S := h ▸ mem_image_of_mem _ ih
      convert this using 1
      push_cast; rw [add_smul, one_smul, add_assoc]
  by_contra hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨n, hn'⟩ := exists_nat_gt ((K + ‖s‖) / ‖c‖)
  have h1 := hK _ (hn n)
  have h2 : (n : ℝ) * ‖c‖ ≤ ‖s + (n : ℝ) • c‖ + ‖s‖ := by
    have := norm_sub_le (s + (n : ℝ) • c) s
    rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at this
    exact this
  rw [div_lt_iff₀ hcpos] at hn'
  linarith

/-- A gauge: positively homogeneous, positive off `0`. -/
structure IsGauge (N : E → ℝ) : Prop where
  smul : ∀ (t : ℝ) (v : E), 0 ≤ t → N (t • v) = t * N v
  neg : ∀ v, N (-v) = N v
  pos : ∀ v, v ≠ 0 → 0 < N v

lemma IsGauge.zero {N : E → ℝ} (hN : IsGauge N) : N 0 = 0 := by
  have := hN.smul 0 0 le_rfl
  simpa using this

/-- **Yi's eq. (10), translation part.** If the linear map `A` sends the unit sphere of the gauge
`N2` onto the unit sphere of the gauge `N1` (bounded, nonempty) translated by `c`, then `c = 0`. -/
theorem cosphere_translate_eq_zero {N1 : F → ℝ} {N2 : E → ℝ} (hN1 : IsGauge N1)
    (hN2 : IsGauge N2) (A : E →L[ℝ] F) {c : F}
    (hA : A '' {α | N2 α = 1} = (fun β => β + c) '' {β | N1 β = 1})
    (hne : {β : F | N1 β = 1}.Nonempty) {K : ℝ} (hK : ∀ β, N1 β = 1 → ‖β‖ ≤ K) : c = 0 := by
  set S1 := {β : F | N1 β = 1}
  set S2 := {α : E | N2 α = 1}
  -- both unit spheres are symmetric
  have hS1 : ∀ β, β ∈ S1 → -β ∈ S1 := fun β hβ => by
    simp only [S1, mem_ofPred_eq, hN1.neg] at hβ ⊢; exact hβ
  have hS2 : ∀ α, α ∈ S2 → -α ∈ S2 := fun α hα => by
    simp only [S2, mem_ofPred_eq, hN2.neg] at hα ⊢; exact hα
  -- `T = A '' S2` is symmetric about `0`, and equals `S1 + c`
  have hT : ∀ γ, γ ∈ A '' S2 → -γ ∈ A '' S2 := by
    rintro _ ⟨α, hα, rfl⟩; exact ⟨-α, hS2 α hα, by simp⟩
  -- so `S1 + 2c = S1`
  have h2 : (fun β => β + 2 • c) '' S1 = S1 := by
    ext β
    constructor
    · rintro ⟨β', hβ', rfl⟩
      -- `β' + c ∈ T`, so `-(β' + c) ∈ T = S1 + c`: `-(β' + c) = β'' + c`, `β'' ∈ S1`
      have h1 : β' + c ∈ A '' S2 := hA ▸ mem_image_of_mem _ hβ'
      obtain ⟨β'', hβ'', he⟩ := (hA ▸ hT _ h1 : -(β' + c) ∈ (fun β => β + c) '' S1)
      have he' : β'' + c = -(β' + c) := he
      have : β' + 2 • c = -β'' := by
        rw [two_smul, eq_neg_iff_add_eq_zero]
        have : β'' = -(β' + c) - c := eq_sub_of_add_eq he'
        rw [this]; abel
      change β' + 2 • c ∈ S1
      rw [this]; exact hS1 _ hβ''
    · intro hβ
      -- `-β ∈ S1`, `-β + c ∈ T`, so `β - c ∈ T = S1 + c`: `β - c = β'' + c`
      have h1 : -β + c ∈ A '' S2 := hA ▸ mem_image_of_mem _ (hS1 β hβ)
      obtain ⟨β'', hβ'', he⟩ := (hA ▸ hT _ h1 : -(-β + c) ∈ (fun β => β + c) '' S1)
      refine ⟨β'', hβ'', ?_⟩
      simp only at he ⊢
      rw [two_smul, ← add_assoc, he]; abel
  have h2c := eq_zero_of_image_add_eq hne (fun β hβ => hK β hβ) h2
  have : (2 : ℝ) • c = 0 := by rw [two_smul, ← two_smul ℕ]; exact h2c
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- **Yi's eq. (10), isometry part.** If `A` sends the unit sphere of `N2` onto the unit sphere of
`N1`, then `N1 (A α) = N2 α` for every `α` (homogeneity). -/
theorem gauge_map_eq_of_cosphere {N1 : F → ℝ} {N2 : E → ℝ} (hN1 : IsGauge N1)
    (hN2 : IsGauge N2) (A : E →L[ℝ] F) (hA : A '' {α | N2 α = 1} ⊆ {β | N1 β = 1}) (α : E) :
    N1 (A α) = N2 α := by
  by_cases h0 : α = 0
  · rw [h0, map_zero, hN1.zero, hN2.zero]
  have hp := hN2.pos α h0
  set α1 := (N2 α)⁻¹ • α
  have hα1 : N2 α1 = 1 := by
    rw [hN2.smul _ _ (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne']
  have h1 : N1 (A α1) = 1 := hA (mem_image_of_mem _ hα1)
  have hα : α = N2 α • α1 := by rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [hα, map_smul, hN1.smul _ _ hp.le, h1, mul_one, hN2.smul _ _ hp.le, hα1, mul_one]

/-- **Yi's eq. (10) ⇒ `dc = 0` and `dF` an isometry.** -/
theorem cosphere_eq_isometry {N1 : F → ℝ} {N2 : E → ℝ} (hN1 : IsGauge N1) (hN2 : IsGauge N2)
    (A : E →L[ℝ] F) {c : F}
    (hA : A '' {α | N2 α = 1} = (fun β => β + c) '' {β | N1 β = 1})
    (hne : {β : F | N1 β = 1}.Nonempty) {K : ℝ} (hK : ∀ β, N1 β = 1 → ‖β‖ ≤ K) :
    c = 0 ∧ ∀ α, N1 (A α) = N2 α := by
  have hc := cosphere_translate_eq_zero hN1 hN2 A hA hne hK
  refine ⟨hc, gauge_map_eq_of_cosphere hN1 hN2 A ?_⟩
  rw [hA, hc]; simp

end MathlibExt.Analysis.Calculus.CosphereTranslate
