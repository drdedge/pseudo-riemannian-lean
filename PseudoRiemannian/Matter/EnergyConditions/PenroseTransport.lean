import Mathlib.Analysis.Calculus.Deriv.Prod
import PseudoRiemannian.Matter.EnergyConditions.PenroseGlobal

/-!
# Transport of affinely parametrized null geodesics on chart overlaps

The transition is used only near a parameter value. The second derivative
of the transition in the coordinate acceleration cancels the inhomogeneous
part of the Christoffel transformation. The metric and tangent transform
by the same Jacobian.
-/

namespace PseudoRiemannian.ChartTransition

open Set Filter Topology
open scoped ContDiff Matrix

variable {n : ℕ} {g g' : MetricField n}

/-- Contract the Christoffel transformation with the forward Jacobian. -/
theorem jacobian_christoffel (e : ChartTransition g g') {x : (Fin n → ℝ)} (hx : x ∈ e.overlap)
    (hg : g'.IsSmooth 1) (a i j : Fin n) :
    ∑ l, jacobian e.toFun x a l * g.christoffel l i j x =
      (∑ b, ∑ c, jacobian e.toFun x b i * jacobian e.toFun x c j *
        g'.christoffel a b c (e.toFun x)) +
      partialDeriv i (fun y => jacobian e.toFun y a j) x := by
  let B := fun d => (∑ b, ∑ c, jacobian e.toFun x b i * jacobian e.toFun x c j *
      g'.christoffel d b c (e.toFun x)) + partialDeriv i (fun y => jacobian e.toFun y d j) x
  let J := jacobian e.toFun x
  have h (l : Fin n) : g.christoffel l i j x = (J⁻¹ *ᵥ B) l := by
    rw [MetricField.christoffel_eq_of_eqOn (g₂ := e.pullbackMetric)
      e.isOpen_overlap hx e.isometry l i j]
    exact g'.pullback_christoffel e.toFun e.overlap e.isOpen_overlap e.mapsTo e.det_ne_zero
      hx hg (e.smooth.of_le (by norm_num)) l i j
  simp_rw [h]
  change (J *ᵥ J⁻¹ *ᵥ B) a = B a
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (e.det_ne_zero x hx)),
    Matrix.one_mulVec]

/-- Contracting a transformed bilinear form with a vector twice. -/
theorem chartQuadratic (J : Matrix (Fin n) (Fin n) ℝ) (v : (Fin n → ℝ)) (B : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, B a b * (∑ i, J a i * v i) * (∑ j, J b j * v j) =
      ∑ i, ∑ j, (∑ a, ∑ b, J a i * J b j * B a b) * v i * v j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

variable {c d : ℝ → (Fin n → ℝ)} {s : ℝ}

private theorem along {f : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ f (c s))
    (hc : DifferentiableAt ℝ c s) :
    HasDerivAt (fun t => f (c t)) (∑ j, partialDeriv j f (c s) * curveVel c j s) s := by
  have hd : HasDerivAt (fun t => f (c t)) (fderiv ℝ f (c s) (deriv c s)) s :=
    hf.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt
  have hv : deriv c s = ∑ j, curveVel c j s • Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    simp
    exact (hasDerivAt_pi.mp hc.hasDerivAt j).deriv.symm
  rw [hv, map_sum] at hd
  convert hd using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

theorem chartVelocity (e : ChartTransition g g') (hc : DifferentiableAt ℝ c s)
    (hx : c s ∈ e.overlap) (he : d =ᶠ[𝓝 s] e.toFun ∘ c) (a : Fin n) :
    curveVel d a s = ∑ i, jacobian e.toFun (c s) a i * curveVel c i s := by
  have h := ((contDiffOn_pi.mp e.smooth a).contDiffAt
    (e.isOpen_overlap.mem_nhds hx)).differentiableAt (by norm_num)
  apply HasDerivAt.deriv
  exact (along h hc).congr_of_eventuallyEq (he.mono fun t ht => congrFun ht a)

theorem chartAccel (e : ChartTransition g g') (hc : ContDiffAt ℝ 2 c s)
    (hx : c s ∈ e.overlap) (he : d =ᶠ[𝓝 s] e.toFun ∘ c) (a : Fin n) :
    curveAcc d a s =
      (∑ i, ∑ j, partialDeriv i (fun y => jacobian e.toFun y a j) (c s) *
        curveVel c i s * curveVel c j s) +
      ∑ j, jacobian e.toFun (c s) a j * curveAcc c j s := by
  have heq : curveVel d a =ᶠ[𝓝 s] fun t => ∑ j, jacobian e.toFun (c t) a j * curveVel c j t := by
    have hmem : ∀ᶠ t in 𝓝 s, c t ∈ e.overlap :=
      hc.continuousAt (e.isOpen_overlap.mem_nhds hx)
    filter_upwards [hc.eventually (by simp), hmem, eventually_eventually_nhds.mpr he]
      with t ht hx' he'
    exact chartVelocity e (ht.differentiableAt (by norm_num)) hx' he' a
  have hvel (j : Fin n) : HasDerivAt (curveVel c j) (curveAcc c j s) s := by
    have hf := (contDiffAt_pi.mp hc j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h : ContDiffAt ℝ 1 (deriv (fun t => c t j)) s := hf.clm_apply contDiffAt_const
    rw [show curveAcc c j s = deriv (deriv (fun t => c t j)) s by
      simp [curveAcc, iteratedDeriv_succ]]
    exact (h.differentiableAt one_ne_zero).hasDerivAt
  have hj (j : Fin n) := along
    (((contDiffOn_jacobian (k := 2) e.isOpen_overlap e.smooth a j).contDiffAt
      (e.isOpen_overlap.mem_nhds hx)).differentiableAt (by norm_num))
    (hc.differentiableAt (by norm_num))
  have ha := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hj j).mul (hvel j)))
  rw [show curveAcc d a s = deriv (curveVel d a) s by
    simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero]; rfl]
  rw [(ha.congr_of_eventuallyEq heq).deriv, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]


/-- Affine geodesic transport through the germ of a coordinate change. -/
theorem geodesicAt (e : ChartTransition g g') (hg : g'.IsSmooth 1)
    (hc : ContDiffAt ℝ 2 c s) (hx : c s ∈ e.overlap) (he : d =ᶠ[𝓝 s] e.toFun ∘ c)
    (hgeo : g.IsGeodesicAt c s) : g'.IsGeodesicAt d s := by
  intro a
  let J := jacobian e.toFun (c s)
  let v := fun j => curveVel c j s
  have h :
      (∑ l, J a l * curveAcc c l s) +
      (∑ i, ∑ j, (∑ l, J a l * g.christoffel l i j (c s)) * v i * v j) = 0 := by
    calc
      _ = ∑ l, J a l * (curveAcc c l s +
          ∑ i, ∑ j, g.christoffel l i j (c s) * v i * v j) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        conv_lhs =>
          enter [2, i]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := Finset.sum_eq_zero fun l _ => by rw [show curveAcc c l s +
        ∑ i, ∑ j, g.christoffel l i j (c s) * v i * v j = 0 from hgeo l, mul_zero]
  unfold J at h
  simp_rw [e.jacobian_christoffel hx hg, add_mul, Finset.sum_add_distrib] at h
  rw [chartAccel e hc hx he a, he.eq_of_nhds]
  simp_rw [chartVelocity e (hc.differentiableAt (by norm_num)) hx he]
  simp only [Function.comp_apply]
  rw [chartQuadratic J v (fun i j => g'.christoffel a i j (e.toFun (c s)))]
  rw [add_assoc, add_comm, add_assoc]
  exact h


/-- Nullity and nonvanishing of a tangent vector are invariant under
a chart transition. The transformed curve can agree just locally. -/
theorem null_tangent (e : ChartTransition g g') (hc : ContDiffAt ℝ 2 c s)
    (hx : c s ∈ e.overlap) (he : d =ᶠ[𝓝 s] e.toFun ∘ c)
    (hn : g.IsNull (c s) (deriv c s)) (hv : deriv c s ≠ 0) :
    ContDiffAt ℝ 2 d s ∧ g'.IsNull (d s) (deriv d s) ∧ deriv d s ≠ 0 := by
  have hd : ContDiffAt ℝ 2 d s :=
    (((e.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      (e.isOpen_overlap.mem_nhds hx)).comp s hc).congr_of_eventuallyEq he
  let J := jacobian e.toFun (c s)
  have hvel : deriv d s = J *ᵥ deriv c s := by
    ext a
    have h := chartVelocity e (hc.differentiableAt (by norm_num)) hx he a
    have h' (j : Fin n) : curveVel c j s = deriv c s j :=
      (hasDerivAt_pi.mp (hc.differentiableAt (by norm_num)).hasDerivAt j).deriv
    simp_rw [h'] at h
    exact ((hasDerivAt_pi.mp (hd.differentiableAt (by norm_num)).hasDerivAt a).deriv.symm).trans h
  refine ⟨hd, ?_, ?_⟩
  · unfold MetricField.IsNull MetricField.inner at hn ⊢
    rw [he.eq_of_nhds, hvel]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    rw [chartQuadratic J (deriv c s) (fun i j => g'.val (e.toFun (c s)) i j)]
    simp_rw [e.val_eq_pullback hx] at hn
    exact hn
  · rw [hvel]
    intro hz
    have h := congrArg (fun v => J⁻¹ *ᵥ v) hz
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (e.det_ne_zero _ hx)),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact hv h

end PseudoRiemannian.ChartTransition

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- A continuous spacetime curve that satisfies the affine null geodesic
equation in one chart satisfies it in every chart through the same point. -/
theorem SplitAtlas.transport (A : SplitAtlas X ι) {γ : ℝ → ℝ × X} {s : ℝ}
    {i j : ι} (hγ : ContinuousAt γ s)
    (hi : γ s ∈ (A.coord i).source) (hj : γ s ∈ (A.coord j).source)
    (hc : ContDiffAt ℝ 2 (A.coord i ∘ γ) s)
    (hg : (A.atlas.chart i).IsGeodesicAt (A.coord i ∘ γ) s)
    (hn : (A.atlas.chart i).IsNull (A.coord i (γ s)) (deriv (A.coord i ∘ γ) s))
    (hv : deriv (A.coord i ∘ γ) s ≠ 0) :
    let d := A.coord j ∘ γ
    ContDiffAt ℝ 2 d s ∧ (A.atlas.chart j).IsGeodesicAt d s ∧
      (A.atlas.chart j).IsNull (d s) (deriv d s) ∧ deriv d s ≠ 0 := by
  let e := A.atlas.transition i j
  have he : A.coord j ∘ γ =ᶠ[𝓝 s] e.toFun ∘ (A.coord i ∘ γ) := by
    have hmem : ∀ᶠ t in 𝓝 s, γ t ∈ (A.coord i).source ∩ (A.coord j).source :=
      hγ (((A.coord i).open_source.inter (A.coord j).open_source).mem_nhds ⟨hi,hj⟩)
    exact hmem.mono fun t ht => (A.change i j (γ t) ht.1 ht.2).symm
  have hx := A.overlap i j (γ s) hi hj
  obtain ⟨hd, hv'⟩ := e.null_tangent hc hx he hn hv
  exact ⟨hd, e.geodesicAt (fun a b => (A.atlas.smooth_chart j a b).of_le (by norm_num))
    hc hx he hg, hv'⟩

end PseudoRiemannian.Penrose
