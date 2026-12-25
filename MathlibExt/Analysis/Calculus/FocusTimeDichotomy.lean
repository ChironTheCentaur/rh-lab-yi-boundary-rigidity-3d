/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.Basic

/-!
# The focus-time dichotomy (Yi 2612.02842, Proposition 3.1, abstract form; BR3 rung 2a)

Yi's Proposition 3.1: along a matched ray `s ↦ y(s)`, the boundary Hessian
`K(s) = Hess_{Σ,p} R(x, y(s), ·)` is semidefinite for every `s` (Yi's condition (ii)), strictly
decreasing in `s` (Lemma 3.2) and positive definite for small `s` (Lemma 3.1). Then either `K(s)` is
positive definite on all of `(0, τ)`, or it vanishes at exactly one focus time `s*`, is positive
definite before it and negative definite after it.

This file proves that dichotomy for any family of quadratic forms `Q s : E → ℝ`. Only continuity of
`s ↦ Q s v` for each fixed `v` is used; no finite dimension, symmetry or linearity is needed.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Calculus.FocusTime

open Set Filter Topology

variable {E : Type*} [Zero E]

/-- `Q s` is positive definite. -/
def PosDef (q : E → ℝ) : Prop := ∀ v, v ≠ 0 → 0 < q v

/-- `Q s` is negative definite. -/
def NegDef (q : E → ℝ) : Prop := ∀ v, v ≠ 0 → q v < 0

/-- **Yi, Proposition 3.1 (abstract form).** Let `Q s` be strictly decreasing in `s` on `(0, τ)`,
semidefinite (of either sign) at every `s`, positive definite for small `s`, and continuous in `s`.
Then either `Q s` is positive definite for every `s ∈ (0, τ)`, or there is a focus time
`s* ∈ (0, τ)` with `Q s*` zero on `v ≠ 0`, positive definite before `s*` and negative definite
after. -/
theorem focus_dichotomy {τ : ℝ} {Q : ℝ → E → ℝ}
    (hmono : ∀ s t, 0 < s → s < t → t < τ → ∀ v, v ≠ 0 → Q t v < Q s v)
    (hsemi : ∀ s ∈ Ioo 0 τ, (∀ v, 0 ≤ Q s v) ∨ (∀ v, Q s v ≤ 0))
    (hpos : ∃ δ > 0, ∀ s ∈ Ioo 0 δ, PosDef (Q s))
    (hcont : ∀ v, ContinuousOn (fun s => Q s v) (Ioo 0 τ)) :
    (∀ s ∈ Ioo 0 τ, PosDef (Q s)) ∨
      ∃ s₀ ∈ Ioo 0 τ, (∀ v, v ≠ 0 → Q s₀ v = 0) ∧ (∀ s ∈ Ioo 0 s₀, PosDef (Q s)) ∧
        ∀ s ∈ Ioo s₀ τ, NegDef (Q s) := by
  by_cases hall : ∀ s ∈ Ioo 0 τ, PosDef (Q s)
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨s₁, hs₁, hns₁⟩ := hall
  obtain ⟨δ, hδ, hδP⟩ := hpos
  set P : Set ℝ := {s | s ∈ Ioo 0 τ ∧ PosDef (Q s)} with hPdef
  -- `P` is a down-set of `(0, τ)`
  have hdown : ∀ s t, 0 < s → s ≤ t → t ∈ P → s ∈ P := by
    intro s t hs hst ht
    rcases hst.lt_or_eq with h | rfl
    · exact ⟨⟨hs, h.trans ht.1.2⟩, fun v hv => (ht.2 v hv).trans (hmono s t hs h ht.1.2 v hv)⟩
    · exact ht
  have hbdd : ∀ s ∈ P, s ≤ s₁ := by
    intro s hs
    by_contra h
    push Not at h
    exact hns₁ (hdown s₁ s hs₁.1 h.le hs).2
  set η := min (δ / 2) (s₁ / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith [hs₁.1])
  have hηP : η ∈ P := by
    have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hηs : η < s₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith [hs₁.1])
    exact ⟨⟨hη0, hηs.trans hs₁.2⟩, hδP η ⟨hη0, hηδ⟩⟩
  have hne : P.Nonempty := ⟨η, hηP⟩
  have hbd : BddAbove P := ⟨s₁, hbdd⟩
  set s₀ := sSup P with hs₀
  have hs₀lo : η ≤ s₀ := le_csSup hbd hηP
  have hs₀hi : s₀ ≤ s₁ := csSup_le hne hbdd
  have hs₀I : s₀ ∈ Ioo 0 τ := ⟨hη0.trans_le hs₀lo, hs₀hi.trans_lt hs₁.2⟩
  -- before `s₀`: positive definite
  have hbefore : ∀ s ∈ Ioo 0 s₀, PosDef (Q s) := by
    intro s hs
    obtain ⟨t, htP, hst⟩ := exists_lt_of_lt_csSup hne hs.2
    exact (hdown s t hs.1 hst.le htP).2
  -- after `s₀`: negative semidefinite, then negative definite
  have hafter_semi : ∀ s ∈ Ioo s₀ τ, ∀ v, Q s v ≤ 0 := by
    intro s hs
    have hsI : s ∈ Ioo 0 τ := ⟨hs₀I.1.trans hs.1, hs.2⟩
    rcases hsemi s hsI with h | h
    · exfalso
      set t := (s₀ + s) / 2
      have ht0 : s₀ < t := by simp only [t]; linarith [hs.1]
      have hts : t < s := by simp only [t]; linarith [hs.1]
      have htI : t ∈ Ioo 0 τ := ⟨hs₀I.1.trans ht0, hts.trans hs.2⟩
      have htP : t ∉ P := fun htP => (not_le.2 ht0) (le_csSup hbd htP)
      have hnt : ¬ PosDef (Q t) := fun h' => htP ⟨htI, h'⟩
      simp only [PosDef, not_forall, not_lt] at hnt
      obtain ⟨w, hw, hQw⟩ := hnt
      have := hmono t s htI.1 hts hs.2 w hw
      linarith [h w]
    · exact h
  -- `Q s₀ = 0` by continuity from both sides
  have hzero : ∀ v, v ≠ 0 → Q s₀ v = 0 := by
    intro v hv
    have hc := (hcont v).continuousAt (Ioo_mem_nhds hs₀I.1 hs₀I.2)
    have hle : Q s₀ v ≤ 0 := by
      refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s₀))) ?_
      have : Ioo s₀ τ ∈ 𝓝[>] s₀ := Ioo_mem_nhdsGT hs₀I.2
      filter_upwards [this] with s hs using hafter_semi s hs v
    have hge : 0 ≤ Q s₀ v := by
      refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s₀))) ?_
      have : Ioo 0 s₀ ∈ 𝓝[<] s₀ := Ioo_mem_nhdsLT hs₀I.1
      filter_upwards [this] with s hs using (hbefore s hs v hv).le
    exact le_antisymm hle hge
  refine ⟨s₀, hs₀I, hzero, hbefore, fun s hs v hv => ?_⟩
  have := hmono s₀ s hs₀I.1 hs.1 hs.2 v hv
  rw [hzero v hv] at this
  exact this

/-- The two cases exclude each other once `E` has a nonzero vector, and the focus time is unique. -/
theorem focus_dichotomy_exclusive [Nontrivial E] {τ : ℝ} {Q : ℝ → E → ℝ} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo 0 τ) (hz : ∀ v, v ≠ 0 → Q s₀ v = 0) : ¬ ∀ s ∈ Ioo 0 τ, PosDef (Q s) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have := h s₀ hs₀ v hv
  rw [hz v hv] at this
  exact lt_irrefl _ this

theorem focus_time_unique [Nontrivial E] {τ : ℝ} {Q : ℝ → E → ℝ} {s₀ s₁ : ℝ}
    (h₀ : (∀ s ∈ Ioo 0 s₀, PosDef (Q s)) ∧ ∀ s ∈ Ioo s₀ τ, NegDef (Q s))
    (hs₁ : s₁ ∈ Ioo 0 τ) (hz₁ : ∀ v, v ≠ 0 → Q s₁ v = 0) : s₁ = s₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  rcases lt_trichotomy s₁ s₀ with h | h | h
  · have := h₀.1 s₁ ⟨hs₁.1, h⟩ v hv; rw [hz₁ v hv] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := h₀.2 s₁ ⟨h, hs₁.2⟩ v hv; rw [hz₁ v hv] at this; exact absurd this (lt_irrefl _)

end MathlibExt.Analysis.Calculus.FocusTime
