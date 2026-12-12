import PseudoRiemannian.Matter.EnergyConditions.PenroseTransport
import PseudoRiemannian.Matter.EnergyConditions.PenroseSplitAtlas
import PseudoRiemannian.Matter.EnergyConditions.PenroseOpenTransport
import PseudoRiemannian.Matter.EnergyConditions.PenroseTubeFrame

/-! Parallel transport under changes of chart. -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped Matrix ContDiff

variable {n : ℕ}

/-- The matrix of the parallel transport equation along a coordinate curve. -/
noncomputable def parallelCoeff (g : MetricField n) (c : ℝ → (Fin n → ℝ)) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  fun t => Matrix.of fun a j => -(∑ i, g.christoffel a i j (c t) * curveVel c i t)

private theorem coeff_apply (g : MetricField n) (c : ℝ → (Fin n → ℝ)) (s : ℝ)
    (w : Fin n → ℝ) (a : Fin n) :
    (parallelCoeff g c s *ᵥ w) a =
      -(∑ i, ∑ j, g.christoffel a i j (c s) * curveVel c i s * w j) := by
  simp only [parallelCoeff, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem mixed_transform (J : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ)
    (B : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, B a b * (J *ᵥ v) a * (J *ᵥ w) b =
      ∑ i, ∑ j, (∑ a, ∑ b, J a i * J b j * B a b) * v i * w j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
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
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

private theorem jacobian_along {c : ℝ → (Fin n → ℝ)} {s : ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ f (c s))
    (hc : DifferentiableAt ℝ c s) :
    HasDerivAt (fun t => f (c t)) (∑ i, partialDeriv i f (c s) * curveVel c i s) s := by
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

/-- The covariant derivative transforms by the tangent Jacobian.
Here `z` is the covariant derivative of the field in the source chart. -/
theorem covariant_change {g g' : MetricField n} (e : ChartTransition g g')
    (hg : g'.IsSmooth 1) {c d w : ℝ → (Fin n → ℝ)} {s : ℝ} {z : Fin n → ℝ}
    (hc : DifferentiableAt ℝ c s) (hx : c s ∈ e.overlap)
    (he : d =ᶠ[𝓝 s] e.toFun ∘ c)
    (hw : HasDerivAt w (parallelCoeff g c s *ᵥ w s + z) s) :
    HasDerivAt (fun t => jacobian e.toFun (c t) *ᵥ w t)
      (parallelCoeff g' d s *ᵥ (jacobian e.toFun (c s) *ᵥ w s) + jacobian e.toFun (c s) *ᵥ z) s := by
  let J := jacobian e.toFun (c s)
  let v := fun i => curveVel c i s
  apply hasDerivAt_pi.mpr
  intro a
  have hJ (j : Fin n) := jacobian_along
    (((contDiffOn_jacobian (k := 2) e.isOpen_overlap e.smooth a j).contDiffAt
      (e.isOpen_overlap.mem_nhds hx)).differentiableAt (by norm_num)) hc
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    fun j _ => (hJ j).mul (hasDerivAt_pi.mp hw j)
  change HasDerivAt (fun t => ∑ j, jacobian e.toFun (c t) a j * w t j) _ s
  convert hd using 1
  rw [Pi.add_apply, coeff_apply, he.eq_of_nhds]
  simp only [Function.comp_apply]
  have hvel : (fun i => curveVel d i s) = J *ᵥ v :=
    funext fun i => e.chartVelocity hc hx he i
  rw [show (∑ i, ∑ j, g'.christoffel a i j (e.toFun (c s)) * curveVel d i s *
      (J *ᵥ w s) j) = ∑ i, ∑ j, (∑ l, ∑ k, J l i * J k j *
          g'.christoffel a l k (e.toFun (c s))) * v i * w s j by
    conv_lhs =>
      enter [2, i, 2, j, 1, 2]
      change (fun i => curveVel d i s) i
      rw [hvel]
    exact mixed_transform J v (w s) _]
  simp_rw [Pi.add_apply, coeff_apply]
  have hG :
      (∑ j, J a j * (-(∑ i, ∑ k, g.christoffel j i k (c s) * v i * w s k))) =
      -(∑ i, ∑ k, (∑ j, J a j * g.christoffel j i k (c s)) * v i * w s k) := by
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  change -_ + (∑ j, J a j * z j) =
    ∑ j, ((∑ i, partialDeriv i (fun y => jacobian e.toFun y a j) (c s) * v i) *
      w s j + J a j * (-(∑ i, ∑ k, g.christoffel j i k (c s) * v i * w s k) + z j))
  simp_rw [mul_add, ← add_assoc, Finset.sum_add_distrib]
  congr 1
  rw [hG]
  unfold J
  simp_rw [e.jacobian_christoffel hx hg, add_mul, Finset.sum_add_distrib]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_comm (f := fun i j =>
    partialDeriv i (fun y => jacobian e.toFun y a j) (c s) * v i * w s j)]
  ring

/-- A parallel field remains parallel in the new chart. -/
theorem parallel_change {g g' : MetricField n} (e : ChartTransition g g')
    (hg : g'.IsSmooth 1) {c d w : ℝ → (Fin n → ℝ)} {s : ℝ}
    (hc : DifferentiableAt ℝ c s) (hx : c s ∈ e.overlap)
    (he : d =ᶠ[𝓝 s] e.toFun ∘ c)
    (hw : HasDerivAt w (parallelCoeff g c s *ᵥ w s) s) :
    HasDerivAt (fun t => jacobian e.toFun (c t) *ᵥ w t)
      (parallelCoeff g' d s *ᵥ (jacobian e.toFun (c s) *ᵥ w s)) s := by
  simpa using covariant_change e hg hc hx he (z := 0) (by simpa using hw)

end PseudoRiemannian.Penrose

namespace PseudoRiemannian.Penrose.SpacetimeAtlas

open Set Filter Topology
open scoped Matrix ContDiff

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

/-- The linear change of tangent coordinates at a spacetime point. -/
noncomputable def tangentJacobian (i j : ι) (p : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  jacobian (A.atlas.transition i j).toFun (A.coord i p)

/-- Tangent coordinate changes compose on any triple overlap. -/
theorem tangentJacobian_comp {i j k : ι} {p : M}
    (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source)
    (hk : p ∈ (A.coord k).source) :
    A.tangentJacobian j k p * A.tangentJacobian i j p = A.tangentJacobian i k p := by
  let x := A.coord i p
  let e := A.atlas.transition i j
  let f := A.atlas.transition j k
  let g := A.atlas.transition i k
  have he : e.toFun x = A.coord j p := A.change i j p hi hj
  have hnear : ∀ᶠ y in 𝓝 x, g.toFun y = f.toFun (e.toFun y) := by
    have hmem : ∀ᶠ y in 𝓝 x, y ∈ (A.coord i).target :=
      (A.coord i).open_target.mem_nhds ((A.coord i).map_source hi)
    have hcont : ContinuousAt (A.coord i).symm x :=
      (A.coord i).symm.continuousAt ((A.coord i).map_source hi)
    have hp : (A.coord i).symm x = p := (A.coord i).left_inv hi
    filter_upwards [hmem, hcont (((A.coord j).open_source.inter
      (A.coord k).open_source).mem_nhds (by rw [hp]; exact ⟨hj, hk⟩))]
      with y hy hq
    let q := (A.coord i).symm y
    have hqi : q ∈ (A.coord i).source := (A.coord i).map_target hy
    have hxy : A.coord i q = y := (A.coord i).right_inv hy
    rw [← hxy, A.change i k q hqi hq.2, A.change i j q hqi hq.1,
      A.change j k q hq.1 hq.2]
  ext a b
  change (∑ l, jacobian f.toFun (A.coord j p) a l * jacobian e.toFun x l b) =
    jacobian g.toFun x a b
  rw [← he]
  have hf : DifferentiableAt ℝ (fun z => f.toFun z a) (e.toFun x) := by
    rw [he]
    exact ((contDiffOn_pi.mp f.smooth a).contDiffAt (f.isOpen_overlap.mem_nhds
      (A.overlap j k p hj hk))).differentiableAt (by norm_num)
  have he' : DifferentiableAt ℝ e.toFun x :=
    (e.smooth.contDiffAt (e.isOpen_overlap.mem_nhds (A.overlap i j p hi hj))).differentiableAt
      (by norm_num)
  have h_eq : (fun y => g.toFun y a) =ᶠ[𝓝 x] fun y => f.toFun (e.toFun y) a :=
    hnear.mono fun y hy => congrFun hy a
  have hh := partialDeriv_comp b hf he'
  unfold jacobian at ⊢
  rw [show partialDeriv b (fun y => g.toFun y a) x =
      partialDeriv b (fun y => f.toFun (e.toFun y) a) x by
    unfold partialDeriv
    rw [h_eq.fderiv_eq]]
  rw [hh]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Each transition is invertible at points of the source overlap. -/
theorem tangentJacobian_det_ne_zero {i j : ι} {p : M}
    (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source) :
    (A.tangentJacobian i j p).det ≠ 0 :=
  (A.atlas.transition i j).det_ne_zero _ (A.overlap i j p hi hj)

/-- Changing from a chart to itself acts as the identity on tangent vectors. -/
theorem tangentJacobian_self {i : ι} {p : M} (hi : p ∈ (A.coord i).source) :
    A.tangentJacobian i i p = 1 := by
  let J := A.tangentJacobian i i p
  have h := congrArg (fun M => J⁻¹ * M) (A.tangentJacobian_comp hi hi hi)
  change J⁻¹ * (J * J) = J⁻¹ * J at h
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul J
    (isUnit_iff_ne_zero.mpr (A.tangentJacobian_det_ne_zero hi hi)), Matrix.one_mul] at h
  exact h

end PseudoRiemannian.Penrose.SpacetimeAtlas

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped Matrix ContDiff

variable {n : ℕ}

/-- Smooth coordinate data give the continuous ODE coefficients needed
for existence and uniqueness on a compact interval. -/
theorem parallelCoeff_continuousOn {g : MetricField n} {c : ℝ → (Fin n → ℝ)}
    {S : Set ℝ} (hg : g.IsSmooth 1) (hm : MapsTo c S g.domain)
    (hc : ∀ t ∈ S, ContDiffAt ℝ 2 c t) (a j : Fin n) :
    ContinuousOn (fun t => parallelCoeff g c t a j) S := by
  change ContinuousOn (fun t => -(∑ i, g.christoffel a i j (c t) * curveVel c i t)) S
  have hterm (i : Fin n) : ContinuousOn
      (fun t => g.christoffel a i j (c t) * curveVel c i t) S := by
    have hΓ := (g.contDiffOn_christoffel (k := 0) (by simpa using hg) a i j).continuousOn
    apply (hΓ.comp (fun t ht => (hc t ht).continuousAt.continuousWithinAt) hm).mul
    intro t ht
    apply ContinuousAt.continuousWithinAt
    show ContinuousAt (curveVel c i) t
    have hd := (contDiffAt_pi.mp (hc t ht) i).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact (hd.clm_apply contDiffAt_const).continuousAt
  have hsum : ContinuousOn (fun t => ∑ i, g.christoffel a i j (c t) * curveVel c i t) S :=
    continuousOn_finsetSum _ fun i _ => hterm i
  exact hsum.neg

/-- For an affine geodesic its velocity is a solution of the parallel equation. -/
theorem velocity_parallel {g : MetricField n} {c : ℝ → (Fin n → ℝ)} {s : ℝ}
    (hc : ContDiffAt ℝ 2 c s) (hgeo : g.IsGeodesicAt c s) :
    HasDerivAt (deriv c) (parallelCoeff g c s *ᵥ deriv c s) s := by
  have h (i : Fin n) : HasDerivAt (curveVel c i) (curveAcc c i s) s := by
    have hf := (contDiffAt_pi.mp hc i).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have h' : ContDiffAt ℝ 1 (deriv (fun t => c t i)) s := hf.clm_apply contDiffAt_const
    rw [show curveAcc c i s = deriv (deriv (fun t => c t i)) s by
      simp [curveAcc, iteratedDeriv_succ]]
    exact (h'.differentiableAt one_ne_zero).hasDerivAt
  have he : ∀ᶠ t in 𝓝 s, ∀ i, deriv c t i = curveVel c i t := by
    filter_upwards [hc.eventually (by simp)] with t ht i
    exact (hasDerivAt_pi.mp (ht.differentiableAt (by norm_num)).hasDerivAt i).deriv.symm
  have hlocal (i : Fin n) : (fun t => deriv c t i) =ᶠ[𝓝 s] curveVel c i :=
    he.mono fun t ht => ht i
  have he' (i : Fin n) : deriv c s i = curveVel c i s := (hlocal i).eq_of_nhds
  apply hasDerivAt_pi.mpr
  intro i
  rw [coeff_apply]
  simp_rw [he']
  exact ((h i).congr_of_eventuallyEq (he.mono fun t ht => ht i)).congr_deriv
    (by have hh := hgeo i; linarith)

/-- The Levi-Civita transport equation differentiates the metric pairing to zero. -/
theorem parallel_inner_hasDerivAt {g : MetricField n} (hg : g.IsSmooth 1)
    {c u w : ℝ → (Fin n → ℝ)} {t : ℝ} (hx : c t ∈ g.domain)
    (hc : DifferentiableAt ℝ c t)
    (hu : HasDerivAt u (parallelCoeff g c t *ᵥ u t) t)
    (hw : HasDerivAt w (parallelCoeff g c t *ᵥ w t) t) :
    HasDerivAt (fun s => g.inner (c s) (u s) (w s)) 0 t := by
  let G := fun i j => g.val (c t) i j
  let C := fun a i j => g.christoffel a i j (c t)
  let v := fun i => curveVel c i t
  let D := fun k i j => partialDeriv k (fun y => g.val y i j) (c t)
  have hG (i j : Fin n) : HasDerivAt (fun s => g.val (c s) i j)
      (∑ k, D k i j * v k) t :=
    jacobian_along ((hg i j).contDiffAt (g.isOpen_domain.mem_nhds hx) |>.differentiableAt
      one_ne_zero) hc
  unfold MetricField.inner
  have h : HasDerivAt (fun s => ∑ i, ∑ j, g.val (c s) i j * u s i * w s j) _ t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hG i j).mul (hasDerivAt_pi.mp hu i)).mul (hasDerivAt_pi.mp hw j)
  convert h using 1
  simp only [coeff_apply, neg_mul, mul_neg, add_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  simp only [← sub_eq_add_neg]
  have h1 :
      (∑ i, ∑ j, (∑ k, D k i j * v k) * u t i * w t j) =
      ∑ k, ∑ i, ∑ j, D k i j * v k * u t i * w t j := by
    simp_rw [Finset.sum_mul]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have h2 :
      (∑ i, ∑ j, G i j * (∑ k, ∑ l, C i k l * v k * u t l) * w t j) =
      ∑ k, ∑ i, ∑ j, (∑ l, C l k i * G l j) * v k * u t i * w t j := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have h3 :
      (∑ i, ∑ j, G i j * u t i * (∑ k, ∑ l, C j k l * v k * w t l)) =
      ∑ k, ∑ i, ∑ j, (∑ l, C l k j * G i l) * v k * u t i * w t j := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hm (k i j : Fin n) : D k i j = (∑ l, C l k i * G l j) + ∑ l, C l k j * G i l := by
    have hc' := g.metric_compatibility hx k i j
    change D k i j - _ - _ = 0 at hc'
    linarith
  change 0 = (∑ i, ∑ j, (∑ k, D k i j * v k) * u t i * w t j) -
    (∑ i, ∑ j, G i j * (∑ k, ∑ l, C i k l * v k * u t l) * w t j) -
    (∑ i, ∑ j, G i j * u t i * (∑ k, ∑ l, C j k l * v k * w t l))
  rw [h1, h2, h3]
  simp_rw [hm, add_mul, Finset.sum_add_distrib]
  ring
namespace SpacetimeAtlas

variable {M : Type*} [TopologicalSpace M] {ι : Type*} (A : SpacetimeAtlas M ι)

local notation "V" => (Fin 4 → ℝ)

/-- The tangent Jacobian takes the curve velocity to its new coordinates. -/
theorem tangentJacobian_velocity {γ : ℝ → M} {s : ℝ} {i j : ι}
    (hγ : ContinuousAt γ s) (hi : γ s ∈ (A.coord i).source)
    (hj : γ s ∈ (A.coord j).source)
    (hc : DifferentiableAt ℝ (A.coord i ∘ γ) s)
    (hd : DifferentiableAt ℝ (A.coord j ∘ γ) s) :
    A.tangentJacobian i j (γ s) *ᵥ deriv (A.coord i ∘ γ) s = deriv (A.coord j ∘ γ) s := by
  have he : A.coord j ∘ γ =ᶠ[𝓝 s] (A.atlas.transition i j).toFun ∘ (A.coord i ∘ γ) := by
    filter_upwards [hγ ((A.coord i).open_source.mem_nhds hi),
      hγ ((A.coord j).open_source.mem_nhds hj)] with t hti htj
    exact (A.change i j _ hti htj).symm
  ext a
  have h := (A.atlas.transition i j).chartVelocity hc (A.overlap i j _ hi hj) he a
  simp_rw [curveVel, (hasDerivAt_pi.mp hc.hasDerivAt _).deriv,
    (hasDerivAt_pi.mp hd.hasDerivAt _).deriv] at h
  exact h.symm

/-- The tangent Jacobian preserves the metric pairing at the seam. -/
theorem tangentJacobian_inner {p : M} {i j : ι}
    (hi : p ∈ (A.coord i).source) (hj : p ∈ (A.coord j).source) (u w : V) :
    (A.atlas.chart j).inner (A.coord j p)
      (A.tangentJacobian i j p *ᵥ u) (A.tangentJacobian i j p *ᵥ w) =
      (A.atlas.chart i).inner (A.coord i p) u w := by
  rw [← A.change i j p hi hj]
  exact SplitAtlas.inner_mulVec_transition (A.atlas.transition i j) (A.overlap i j p hi hj) u w

/-- Chart changes along a continuous curve preserve the parallel equation at
every parameter where both chart sources contain the point. -/
theorem parallel_change_at {γ : ℝ → M} {w : ℝ → V} {s : ℝ} {i j : ι}
    (hγ : ContinuousAt γ s) (hi : γ s ∈ (A.coord i).source)
    (hj : γ s ∈ (A.coord j).source) (hc : DifferentiableAt ℝ (A.coord i ∘ γ) s)
    (hw : HasDerivAt w (parallelCoeff (A.atlas.chart i) (A.coord i ∘ γ) s *ᵥ w s) s) :
    HasDerivAt (fun t => A.tangentJacobian i j (γ t) *ᵥ w t)
      (parallelCoeff (A.atlas.chart j) (A.coord j ∘ γ) s *ᵥ
        (A.tangentJacobian i j (γ s) *ᵥ w s)) s := by
  have he : A.coord j ∘ γ =ᶠ[𝓝 s] (A.atlas.transition i j).toFun ∘ (A.coord i ∘ γ) := by
    filter_upwards [hγ ((A.coord i).open_source.mem_nhds hi),
      hγ ((A.coord j).open_source.mem_nhds hj)] with t hti htj
    exact (A.change i j _ hti htj).symm
  exact parallel_change (A.atlas.transition i j)
    (fun a b => (A.atlas.smooth_chart j a b).of_le (by norm_num)) hc
    (A.overlap i j _ hi hj) he hw

/-- A left-chart solution and a right-chart solution matched at one switch time
agree after conversion throughout the whole overlap interval. -/
theorem parallel_overlap_unique {γ : ℝ → M} {u w : ℝ → V}
    {a b r : ℝ} {i j : ι} (hr : r ∈ Icc a b)
    (hγ : ∀ t ∈ Icc a b, ContinuousAt γ t)
    (hi : ∀ t ∈ Icc a b, γ t ∈ (A.coord i).source)
    (hj : ∀ t ∈ Icc a b, γ t ∈ (A.coord j).source)
    (hci : ∀ t ∈ Icc a b, DifferentiableAt ℝ (A.coord i ∘ γ) t)
    (hcj : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 (A.coord j ∘ γ) t)
    (hu : ∀ t ∈ Icc a b,
      HasDerivAt u (parallelCoeff (A.atlas.chart i) (A.coord i ∘ γ) t *ᵥ u t) t)
    (hw : ∀ t ∈ Icc a b,
      HasDerivAt w (parallelCoeff (A.atlas.chart j) (A.coord j ∘ γ) t *ᵥ w t) t)
    (he : A.tangentJacobian i j (γ r) *ᵥ u r = w r) :
    EqOn (fun t => A.tangentJacobian i j (γ t) *ᵥ u t) w (Icc a b) := by
  apply matrix_solution_unique (parallelCoeff_continuousOn
    (fun k l => (A.atlas.smooth_chart j k l).of_le (by norm_num))
    (fun t ht => by
      change A.coord j (γ t) ∈ (A.atlas.chart j).domain
      rw [← A.target]
      exact (A.coord j).map_source (hj t ht)) hcj) _ hw hr he
  intro t ht
  exact A.parallel_change_at (hγ t ht) (hi t ht) (hj t ht) (hci t ht) (hu t ht)

/-- Two choices of switch time yield the same right-chart continuation,
provided the interval between the switches lies in both charts. -/
theorem parallel_switch_independent {γ : ℝ → M} {u w z : ℝ → V}
    {r s b : ℝ} {i j : ι} (hrs : r ≤ s) (hsb : s ≤ b)
    (hγ : ∀ t ∈ Icc r s, ContinuousAt γ t)
    (hi : ∀ t ∈ Icc r s, γ t ∈ (A.coord i).source)
    (hj : ∀ t ∈ Icc r b, γ t ∈ (A.coord j).source)
    (hci : ∀ t ∈ Icc r s, DifferentiableAt ℝ (A.coord i ∘ γ) t)
    (hcj : ∀ t ∈ Icc r b, ContDiffAt ℝ 2 (A.coord j ∘ γ) t)
    (hu : ∀ t ∈ Icc r s,
      HasDerivAt u (parallelCoeff (A.atlas.chart i) (A.coord i ∘ γ) t *ᵥ u t) t)
    (hw : ∀ t ∈ Icc r b,
      HasDerivAt w (parallelCoeff (A.atlas.chart j) (A.coord j ∘ γ) t *ᵥ w t) t)
    (hz : ∀ t ∈ Icc s b,
      HasDerivAt z (parallelCoeff (A.atlas.chart j) (A.coord j ∘ γ) t *ᵥ z t) t)
    (her : A.tangentJacobian i j (γ r) *ᵥ u r = w r)
    (hes : A.tangentJacobian i j (γ s) *ᵥ u s = z s) :
    EqOn w z (Icc s b) := by
  have hsub : Icc r s ⊆ Icc r b := Icc_subset_Icc le_rfl hsb
  have h := A.parallel_overlap_unique ⟨le_rfl, hrs⟩ hγ hi
    (fun t ht => hj t (hsub ht)) hci (fun t ht => hcj t (hsub ht)) hu
    (fun t ht => hw t (hsub ht)) her
  have hsub' : Icc s b ⊆ Icc r b := Icc_subset_Icc hrs le_rfl
  refine matrix_solution_unique (parallelCoeff_continuousOn
    (fun k l => (A.atlas.smooth_chart j k l).of_le (by norm_num))
    (fun t ht => ?_) (fun t ht => hcj t (hsub' ht)))
    (fun t ht => hw t (hsub' ht)) hz ⟨le_rfl, hsb⟩ ((h ⟨hrs, le_rfl⟩).symm.trans hes)
  change A.coord j (γ t) ∈ (A.atlas.chart j).domain
  rw [← A.target]
  exact (A.coord j).map_source (hj t (hsub' ht))

end SpacetimeAtlas

end PseudoRiemannian.Penrose
