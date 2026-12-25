# 3D Boundary Rigidity from Semidefinite Boundary Hessians of Distance Difference Functions — Yi Theorem 1 (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **Yuchao Yi (December 2026, `arXiv:2612.02842`, Theorem 1 `(ii) ⇒ (i)`)** in dimension 3 with **zero remaining auxiliary named hypotheses**:

1. **`yi_boundary_rigidity_3d`** — Under simplicity on an open ambient `U ⊆ closedBall 0 R`, geodesic convexity of compact `M ⊆ U`, immersed `C³` chart cover and `C²` defining function of `∂M`, equal induced boundary metrics, strict inwardness, Yi's semidefinite boundary Hessian condition `(ii)` in every immersed chart, and inward unit conormals entering `interior M`, constructs a continuous bijection `F : M → M` fixing `∂M` that maps `interior M` onto `interior M`, preserves all boundary and interior distances, and is a `C¹` isometry on `interior M`.
2. **`yi_boundary_rigidity_two_metric_witness`** — Genuine two-metric witness (`G₁ = flatCometric 3` and sheared cometric `G₂ ≠ G₁` supported in `ball 0 (1/2)`) simultaneously discharging every geometric and analytic hypothesis of `yi_boundary_rigidity_3d` on `M = closedBall 0 1 ⊆ U = ball 0 (3/2)`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
