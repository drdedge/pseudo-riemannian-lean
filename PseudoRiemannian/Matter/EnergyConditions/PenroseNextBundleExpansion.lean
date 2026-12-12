import PseudoRiemannian.Matter.EnergyConditions.PenroseInitial

/-! # Expansion along a parametrized surface patch -/

namespace PseudoRiemannian.Penrose

open Set
open scoped ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable (g : MetricField 4) (p k : B → V)

/-- Parametric tangent vectors of the surface. -/
noncomputable def patchTangent (y : B) (i : Fin 2) : V :=
  fderiv ℝ p y (Pi.single i 1)

/-- Covariant differentiation of a field defined only along the patch. -/
noncomputable def patchDerivative (y : B) (i : Fin 2) : V :=
  fun ρ => fderiv ℝ k y (Pi.single i 1) ρ +
    ∑ μ : Fin 4, patchTangent p y i μ *
      ∑ σ : Fin 4, g.christoffel ρ μ σ (p y) * k y σ

/-- The trace of the covariant derivative of a field along a patch,
using the inverse of the induced Gram matrix. -/
noncomputable def patchExpansion (y : B) : ℝ :=
  let a := g.inner (p y) (patchTangent p y 0) (patchTangent p y 0)
  let b := g.inner (p y) (patchTangent p y 0) (patchTangent p y 1)
  let d := g.inner (p y) (patchTangent p y 1) (patchTangent p y 1)
  let F := fun i j => g.inner (p y) (patchDerivative g p k y i) (patchTangent p y j)
  (d * F 0 0 - b * F 0 1 - b * F 1 0 + a * F 1 1) / (a * d - b ^ 2)

private theorem continuous_inner {u : B} (hg : g.IsSmooth 1)
    (hp : ContinuousAt p u) (hx : p u ∈ g.domain)
    {f h : B → V} (hf : ContinuousAt f u) (hh : ContinuousAt h u) :
    ContinuousAt (fun y => g.inner (p y) (f y) (h y)) u := by
  unfold MetricField.inner
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((((hg i j).continuousOn.continuousAt ((g.isOpen_domain).mem_nhds hx)).comp hp).mul
    ((continuous_apply i).continuousAt.comp hf)).mul ((continuous_apply j).continuousAt.comp hh))

/-- With (C^2) parametrization and (C^1) normal field, the surface trace
is continuous at a centre where the tangent frame is orthonormal. -/
theorem continuousAt_patchExpansion {u : B} (hg : g.IsSmooth 1)
    (hp : ContDiffAt ℝ 2 p u) (hk : ContDiffAt ℝ 1 k u) (hx : p u ∈ g.domain)
    (hO : ∀ i j, g.inner (p u) (patchTangent p u i) (patchTangent p u j) =
      if i = j then 1 else 0) :
    ContinuousAt (patchExpansion g p k) u := by
  have hP (i : Fin 2) : ContinuousAt (fun y => patchTangent p y i) u :=
    ((hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffAt_const).continuousAt
  have hK (i : Fin 2) : ContinuousAt (fun y => fderiv ℝ k y (Pi.single i 1)) u :=
    ((hk.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      contDiffAt_const).continuousAt
  have hD (i : Fin 2) : ContinuousAt (fun y => patchDerivative g p k y i) u := by
    apply continuousAt_pi.mpr
    intro ρ
    unfold patchDerivative
    apply ((continuous_apply ρ).continuousAt.comp (hK i)).add
    refine tendsto_finsetSum _ fun μ _ =>
      ((continuous_apply μ).continuousAt.comp (hP i)).mul ?_
    refine tendsto_finsetSum _ fun σ _ => ?_
    have hΓ := (g.contDiffOn_christoffel (k := 0) (by simpa using hg) ρ μ σ).continuousOn
    exact ((hΓ.continuousAt (g.isOpen_domain.mem_nhds hx)).comp hp.continuousAt).mul
      ((continuous_apply σ).continuousAt.comp hk.continuousAt)
  have ha := continuous_inner g p hg hp.continuousAt hx (hP 0) (hP 0)
  have hb := continuous_inner g p hg hp.continuousAt hx (hP 0) (hP 1)
  have hd := continuous_inner g p hg hp.continuousAt hx (hP 1) (hP 1)
  have hF (i j : Fin 2) := continuous_inner g p hg hp.continuousAt hx (hD i) (hP j)
  exact ((((hd.mul (hF 0 0)).sub (hb.mul (hF 0 1))).sub (hb.mul (hF 1 0))).add
    (ha.mul (hF 1 1))).div ((ha.mul hd).sub (hb.pow 2))
      (by simp [hO])

/-- At an orthonormal centre the inverse Gram matrix is the identity. -/
theorem patchExpansion_eq_trace {u : B}
    (hO : ∀ i j, g.inner (p u) (patchTangent p u i) (patchTangent p u j) =
      if i = j then 1 else 0) :
    patchExpansion g p k u =
      ∑ i, g.inner (p u) (patchDerivative g p k u i) (patchTangent p u i) := by
  simp [patchExpansion, Fin.sum_univ_two, hO]

end PseudoRiemannian.Penrose
