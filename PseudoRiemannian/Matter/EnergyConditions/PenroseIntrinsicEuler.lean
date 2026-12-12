import PseudoRiemannian.Matter.EnergyConditions.PenroseNextTransport

/-! # From weighted momentum to the affinely parametrized geodesic equation -/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff Matrix

variable {n : ℕ} {g : MetricField n}
local notation "V" => (Fin n → ℝ)

private theorem coordinate_chain {c : ℝ → V} {s : ℝ} {f : V → ℝ}
    (hf : DifferentiableAt ℝ f (c s)) (hc : DifferentiableAt ℝ c s) :
    HasDerivAt (fun t => f (c t)) (∑ i, partialDeriv i f (c s) * deriv c s i) s := by
  have hd : HasDerivAt (fun t => f (c t)) (fderiv ℝ f (c s) (deriv c s)) s :=
    hf.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt
  have hv : deriv c s = ∑ j, deriv c s j • Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum] at hd
  convert hd using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

private theorem contracted_lower {x : V} (hx : x ∈ g.domain) (i : Fin n) (v : V) (r : ℝ) :
    r * (∑ j, ∑ k, g.christoffelLower i j k x * v j * v k) =
    (∑ j, (∑ k, partialDeriv k (fun y => g.val y i j) x * v k) * (r * v j)) -
      (r / 2) * ∑ j, ∑ k, partialDeriv i (fun y => g.val y j k) x * v j * v k := by
  let D := fun k j => partialDeriv k (fun y => g.val y i j) x
  have hswap : (∑ j, ∑ k, D j k * v j * v k) = ∑ j, ∑ k, D k j * v j * v k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hzero := congrArg (fun z : ℝ => (r/2) * z) hswap
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr hzero)
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  unfold MetricField.christoffelLower D
  rw [g.partialDeriv_val_symm hx j k i, g.partialDeriv_val_symm hx k j i]
  ring

private theorem raised_sum {x : V} (v : V) (l : Fin n) :
    (∑ i, g.inv x l i * ∑ j, ∑ k, g.christoffelLower i j k x * v j * v k) =
      ∑ j, ∑ k, g.christoffel l j k x * v j * v k := by
  simp only [MetricField.christoffel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem weighted_velocity_parallel (hg : g.IsSmooth 2) {c w : ℝ → V} {t r : ℝ}
    (hx : c t ∈ g.domain) (hc : DifferentiableAt ℝ c t) (hw : DifferentiableAt ℝ w t)
    (he : w t = r • deriv c t)
    (hm : ∀ i, HasDerivAt (fun s => (g.val (c s) *ᵥ w s) i)
      ((r / 2) * ∑ j, ∑ k, partialDeriv i (fun x => g.val x j k) (c t) *
        deriv c t j * deriv c t k) t) (l : Fin n) :
    deriv w t l + r * (∑ j, ∑ k, g.christoffel l j k (c t) * deriv c t j * deriv c t k) = 0 := by
  let v := deriv c t
  let L := fun i => ∑ j, ∑ k, g.christoffelLower i j k (c t) * v j * v k
  have hL : g.val (c t) *ᵥ deriv w t = -(r • L) := by
    ext i
    have hd (j) := coordinate_chain
      (((hg i j).contDiffAt (g.isOpen_domain.mem_nhds hx)).differentiableAt (by norm_num)) hc
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hd j).mul (hasDerivAt_pi.mp hw.hasDerivAt j)
    have hsum := h.unique (hm i)
    rw [Finset.sum_add_distrib, he] at hsum
    simp only [Pi.smul_apply, smul_eq_mul] at hsum
    change (∑ j, g.val (c t) i j * deriv w t j) = -(r * L i)
    unfold L v
    rw [contracted_lower hx]
    exact (eq_sub_of_add_eq' hsum).trans (neg_sub _ _).symm
  have h := congrArg (fun z => g.inv (c t) *ᵥ z) hL
  rw [Matrix.mulVec_mulVec, g.inv_mul hx, Matrix.one_mulVec,
    Matrix.mulVec_neg, Matrix.mulVec_smul] at h
  rw [h, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← raised_sum]
  exact neg_add_cancel _

theorem geodesic_of_weighted_velocity (hg : g.IsSmooth 2) {c w δ : ℝ → V} {t u r : ℝ}
    (hx : c t ∈ g.domain) (hc : DifferentiableAt ℝ c t) (hw : DifferentiableAt ℝ w t)
    (he : w t = r • deriv c t)
    (hm : ∀ i, HasDerivAt (fun s => (g.val (c s) *ᵥ w s) i)
      ((r / 2) * ∑ j, ∑ k, partialDeriv i (fun x => g.val x j k) (c t) *
        deriv c t j * deriv c t k) t)
    (hd : ContDiffAt ℝ 2 δ u) (hp : δ u = c t) (hv : deriv δ u = w t)
    (ha : deriv (deriv δ) u = r • deriv w t) : g.IsGeodesicAt δ u := by
  have hvel (i : Fin n) : curveVel δ i =ᶠ[𝓝 u] fun s => deriv δ s i := by
    filter_upwards [hd.eventually (by simp)] with s hs
    exact (hasDerivAt_pi.mp (hs.differentiableAt (by norm_num)).hasDerivAt i).deriv
  have hvel' (i : Fin n) : curveVel δ i u = r * deriv c t i := by
    rw [(hvel i).eq_of_nhds, hv, he]
    rfl
  intro l
  have hacc : curveAcc δ l u = r * deriv w t l := by
    have hh : ContDiffAt ℝ 1 (deriv δ) u :=
      (hd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
    have h' := (hasDerivAt_pi.mp (hh.differentiableAt one_ne_zero).hasDerivAt l).deriv
    rw [ha] at h'
    simp only [curveAcc, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (hvel l).deriv_eq.trans h'
  simp only [hacc,hvel',hp]
  have h := congrArg (fun x : ℝ => r * x) (weighted_velocity_parallel hg hx hc hw he hm l)
  rw [mul_zero, mul_add] at h
  refine Eq.trans ?_ h
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end PseudoRiemannian.Penrose
