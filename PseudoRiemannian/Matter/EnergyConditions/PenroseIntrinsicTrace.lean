import PseudoRiemannian.Matter.EnergyConditions.PenroseNextBundleCovariance

/-! # The surface trace in arbitrary nondegenerate parameters -/

namespace PseudoRiemannian.Penrose

open Filter
open scoped Topology ContDiff Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

noncomputable def patchGramDet (g : MetricField 4) (p : B → V) (u : B) : ℝ :=
  let t := patchTangent p u
  g.inner (p u) (t 0) (t 0) * g.inner (p u) (t 1) (t 1) -
    g.inner (p u) (t 0) (t 1) ^ 2

private theorem continuous_trace_inner (g : MetricField 4) (p : B → V) {u : B} (hg : g.IsSmooth 1)
    (hp : ContinuousAt p u) (hx : p u ∈ g.domain)
    {f h : B → V} (hf : ContinuousAt f u) (hh : ContinuousAt h u) :
    ContinuousAt (fun y => g.inner (p y) (f y) (h y)) u := by
  unfold MetricField.inner
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (((((hg i j).continuousOn.continuousAt ((g.isOpen_domain).mem_nhds hx)).comp hp).mul
    ((continuous_apply i).continuousAt.comp hf)).mul ((continuous_apply j).continuousAt.comp hh))

variable {g g' : MetricField 4} {p k q l : B → V} {u v : B} {r : B → B}

theorem continuousAt_patchGramDet (hg : g.IsSmooth 1)
    (hp : ContDiffAt ℝ 2 p u) (hx : p u ∈ g.domain) :
    ContinuousAt (patchGramDet g p) u := by
  have hP (i : Fin 2) : ContinuousAt (fun y => patchTangent p y i) u :=
    ((hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      contDiffAt_const).continuousAt
  have hG (i j : Fin 2) := continuous_trace_inner g p hg hp.continuousAt hx (hP i) (hP j)
  exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).pow 2)

theorem continuousAt_patchExpansion_of_det_ne (hg : g.IsSmooth 1)
    (hp : ContDiffAt ℝ 2 p u) (hk : ContDiffAt ℝ 1 k u) (hx : p u ∈ g.domain)
    (hne : patchGramDet g p u ≠ 0) :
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
  have ha := continuous_trace_inner g p hg hp.continuousAt hx (hP 0) (hP 0)
  have hb := continuous_trace_inner g p hg hp.continuousAt hx (hP 0) (hP 1)
  have hd := continuous_trace_inner g p hg hp.continuousAt hx (hP 1) (hP 1)
  have hF (i j : Fin 2) := continuous_trace_inner g p hg hp.continuousAt hx (hD i) (hP j)
  exact ((((hd.mul (hF 0 0)).sub (hb.mul (hF 0 1))).sub (hb.mul (hF 1 0))).add
    (ha.mul (hF 1 1))).div ((ha.mul hd).sub (hb.pow 2))
      hne

theorem patchGramDet_changeChart (φ : ChartTransition g g')
    (hx : p u ∈ φ.overlap) (hp : DifferentiableAt ℝ p u)
    (hp' : DifferentiableAt ℝ q u) (hc : q =ᶠ[𝓝 u] φ.toFun ∘ p) :
    patchGramDet g' q u = patchGramDet g p u := by
  let J := jacobian φ.toFun (p u)
  have hEq : q u = φ.toFun (p u) := hc.eq_of_nhds
  have ht (i : Fin 2) : patchTangent q u i = J *ᵥ patchTangent p u i := by
    let l (t : ℝ) : B := u + t • Pi.single i 1
    have hld : HasDerivAt l (Pi.single i 1) 0 := by
      simpa [l] using (((hasDerivAt_id' (0 : ℝ)).smul_const
        (Pi.single i (1 : ℝ) : B)).const_add u)
    have hl : l 0 = u := by simp [l]
    have hlT : Tendsto l (𝓝 0) (𝓝 (l 0)) := hld.continuousAt
    rw [hl] at hlT
    have hL {f : B → V} (h : DifferentiableAt ℝ f u) :
        HasDerivAt (f ∘ l) (patchTangent f u i) 0 := by
      have h' : DifferentiableAt ℝ f (l 0) := hl.symm ▸ h
      simpa only [hl, patchTangent] using h'.hasFDerivAt.comp_hasDerivAt 0 hld
    have hcomp : q ∘ l =ᶠ[𝓝 (0 : ℝ)] φ.toFun ∘ (p ∘ l) :=
      hc.comp_tendsto hlT
    have hx₀ : (p ∘ l) 0 ∈ φ.overlap := by simpa [hl] using hx
    ext μ
    have h₀ := φ.chartVelocity (hL hp).differentiableAt hx₀ hcomp μ
    have hs (ν : Fin 4) : curveVel (p ∘ l) ν 0 = patchTangent p u i ν :=
      (hasDerivAt_pi.mp (hL hp) ν).deriv
    have hs' : curveVel (q ∘ l) μ 0 = patchTangent q u i μ :=
      (hasDerivAt_pi.mp (hL hp') μ).deriv
    change patchTangent q u i μ = ∑ ν, J μ ν * patchTangent p u i ν
    simpa only [hs', hs, Function.comp_apply, hl, J] using h₀
  unfold patchGramDet
  simp only [hEq, ht, show ∀ a b, g'.inner (φ.toFun (p u)) (J *ᵥ a) (J *ᵥ b) =
    g.inner (p u) a b from SplitAtlas.inner_mulVec_transition φ hx]

private theorem tangent_reparam (hr : DifferentiableAt ℝ r u)
    (hq : DifferentiableAt ℝ q (r u)) (hp : p =ᶠ[𝓝 u] q ∘ r) (i : Fin 2) :
    patchTangent p u i =
      fderiv ℝ r u (Pi.single i 1) 0 • patchTangent q (r u) 0 +
      fderiv ℝ r u (Pi.single i 1) 1 • patchTangent q (r u) 1 := by
  have decomp (z : B) : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  unfold patchTangent
  rw [hp.fderiv_eq, fderiv_comp u hq hr, ContinuousLinearMap.comp_apply]
  conv => lhs; rw [decomp (fderiv ℝ r u (Pi.single i 1))]
  rw [map_add, map_smul, map_smul]

private theorem derivative_reparam (g : MetricField 4) (hr : DifferentiableAt ℝ r u)
    (hq : DifferentiableAt ℝ q (r u)) (hl : DifferentiableAt ℝ l (r u))
    (hp : p =ᶠ[𝓝 u] q ∘ r) (hk : k =ᶠ[𝓝 u] l ∘ r) (i : Fin 2) :
    patchDerivative g p k u i =
      fderiv ℝ r u (Pi.single i 1) 0 • patchDerivative g q l (r u) 0 +
      fderiv ℝ r u (Pi.single i 1) 1 • patchDerivative g q l (r u) 1 := by
  have h₁ : p u = q (r u) := hp.eq_of_nhds
  have h₂ : k u = l (r u) := hk.eq_of_nhds
  ext ρ
  unfold patchDerivative
  rw [show fderiv ℝ k u (Pi.single i 1) = _ from tangent_reparam hr hl hk i,
    tangent_reparam hr hq hp i, h₁, h₂]
  simp only [patchTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]
  ring

private theorem inner_mix (g : MetricField 4) (x a b c d : V) (m n s t : ℝ) :
    g.inner x (m • a + n • b) (s • c + t • d) =
      m * (s * g.inner x a c + t * g.inner x a d) +
      n * (s * g.inner x b c + t * g.inner x b d) := by
  have ha (u v w : V) : g.inner x (u + v) w = g.inner x u w + g.inner x v w :=
    g.inner_add_left x u v w
  have hb (u v w : V) : g.inner x u (v + w) = g.inner x u v + g.inner x u w :=
    g.inner_add_right x u v w
  have hc (r : ℝ) (u v : V) : g.inner x (r • u) v = r * g.inner x u v :=
    g.inner_smul_left x r u v
  have hd (r : ℝ) (u v : V) : g.inner x u (r • v) = r * g.inner x u v :=
    g.inner_smul_right x r u v
  rw [ha, hc, hc, hb, hb, hd, hd, hd, hd]

/-- Trace invariance only needs first derivatives of the change of parameters.
The reference frame need not be orthonormal. -/
theorem patchExpansion_reparam (hr : DifferentiableAt ℝ r u) (hv : r u = v)
    (hq : DifferentiableAt ℝ q v) (hl : DifferentiableAt ℝ l v)
    (hp : p =ᶠ[𝓝 u] q ∘ r) (hk : k =ᶠ[𝓝 u] l ∘ r)
    (hd : patchGramDet g p u ≠ 0)
    (hO : ∀ i j, g.inner (q v) (patchTangent q v i) (patchTangent q v j) =
      if i = j then 1 else 0) :
    patchExpansion g p k u = patchExpansion g q l v := by
  subst v
  have he : p u = q (r u) := hp.eq_of_nhds
  rw [patchExpansion_eq_trace g q l hO, Fin.sum_univ_two]
  unfold patchExpansion
  apply (div_eq_iff hd).mpr
  simp only [patchGramDet, he, derivative_reparam g hr hq hl hp hk,
    tangent_reparam hr hq hp, inner_mix, hO]
  norm_num
  ring

end PseudoRiemannian.Penrose
