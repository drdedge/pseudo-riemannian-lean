import PseudoRiemannian.Matter.EnergyConditions.TrappedSurfaceChart
import PseudoRiemannian.Matter.EnergyConditions.FocusingInstances
import PseudoRiemannian.Basic.Geodesic

/-!
# Affine null rays and the endpoint obstruction for Schwarzschild

Verify the second-order equation on the open interval of affine parameters.
The Kretschmann scalar diverges as the radius decreases to zero, which rules
out a continuous endpoint in *any* target carrying a continuous scalar that
agrees with this contraction along the image. In particular this obstruction
is independent of leaving the original chart. No general Penrose hypotheses
or global extension construction are used here.
-/

open Filter Set
open scoped Topology ContDiff
namespace PseudoRiemannian

/-- A regular integral curve of an affine null congruence solves the actual
second-order coordinate geodesic equation, with null nonzero velocity. -/
theorem MetricField.IsTwistFreeAffineNullCongruence.integral_geodesic
    {n : ℕ} {g : MetricField n} {k : (Fin n → ℝ) → Fin n → ℝ}
    (hk : g.IsTwistFreeAffineNullCongruence k)
    {γ : ℝ → Fin n → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hγ : ∀ t ∈ I, γ t ∈ g.domain ∧ HasDerivAt γ (k (γ t)) t) :
    g.IsGeodesic γ I ∧ ∀ t ∈ I, g.IsNull (γ t) (deriv γ t) ∧ deriv γ t ≠ 0 := by
  have hvel (t : ℝ) (ht : t ∈ I) (μ : Fin n) : curveVel γ μ t = k (γ t) μ :=
    (hasDerivAt_pi.mp (hγ t ht).2 μ).deriv
  refine ⟨fun t ht => ⟨(hγ t ht).1, ?_⟩, ?_⟩
  · intro a
    have hdiff : DifferentiableAt ℝ (fun y => k y a) (γ t) :=
      ((hk.smooth a).differentiableOn (by norm_num) _ (hγ t ht).1).differentiableAt
        (g.isOpen_domain.mem_nhds (hγ t ht).1)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t (hγ t ht).2
    have hv : k (γ t) = ∑ i : Fin n, k (γ t) i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have heq : curveVel γ a =ᶠ[𝓝 t] fun l => k (γ l) a :=
      by
        filter_upwards [hI.mem_nhds ht] with l hl
        exact hvel l hl a
    have ha : curveAcc γ a t =
        ∑ i, k (γ t) i * partialDeriv i (fun y => k y a) (γ t) := by
      rw [curveAcc, iteratedDeriv_succ, iteratedDeriv_one]
      change deriv (curveVel γ a) t = _
      rw [heq.deriv_eq]
      calc
        _ = fderiv ℝ (fun y => k y a) (γ t) (k (γ t)) := hcomp.deriv
        _ = _ := by
          conv_lhs => rw [hv]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl
    simp_rw [ha, hvel t ht]
    have h := hk.geodesic _ (hγ t ht).1 a
    simp only [MetricField.covDerivVector, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at h
    refine Eq.trans ?_ h
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro t ht
    rw [(hγ t ht).2.deriv]
    exact ⟨hk.null _ (hγ t ht).1, hk.nonvanishing _ (hγ t ht).1⟩

namespace RoundSphere

variable {M s : ℝ} {x : Fin 4 → ℝ}

/-- The variation used for the null second fundamental form is realized by the
exact radial trajectories. Their time and radius are independent of the angular
label, so varying that label transports the angular tangent vectors unchanged. -/
theorem normal_secondForm_along_ray (M s : ℝ) (x : Fin 4 → ℝ)
    (n : Ω) (u v : T n) :
    secondForm (x 1) n (normal M (x 1) s n) u v =
      deriv (fun l => induced (schwarzschildRadialNullCurve M s x l 1) n u v) 0 / 2 := by
  simp [secondForm, normal, schwarzschildRadialNullCurve, sub_eq_add_neg]

/-- At the initial point the curve velocity is the future radial null normal
used in the trace calculation and its expansion gives exactly the time to r = 0. -/
theorem null_ray_initial_data (hx : x ∈ schwarzschildInterior M) (hs : s ^ 2 = 1) :
    let γ := schwarzschildRadialNullCurve M s x
    let n := polar (x 2, x 3)
    let k := lift x (deriv γ 0)
    γ 0 = x ∧ k = normal M (x 1) s n ∧
      metric M (x 1) n k k = 0 ∧ metric M (x 1) n (future n) k < 0 ∧
      expansion (x 1) n k < 0 ∧ -2 / expansion (x 1) n k = x 1 := by
  intro γ n k
  have h0 : γ 0 = x := schwarzschildRadialNullCurve_zero M s x (by linarith [hx.2.1])
  have hd : deriv γ 0 = schwarzschildNull M s (γ 0) :=
    (schwarzschildRadialNullCurve_integral (s := s) hx hx.1 0 ⟨le_rfl, le_rfl⟩).2.deriv
  have hv : k = normal M (x 1) s n := by
    unfold k
    rw [hd, h0]
    exact normal_eq_schwarzschild M s x
  refine ⟨h0, hv, ?_⟩
  rw [hv, expansion_normal]
  refine ⟨normal_null M _ hs n, normal_future hx.1 hx.2.1 s n,
    div_neg_of_neg_of_pos (by norm_num) hx.1, ?_⟩
  field_simp [hx.1.ne']

/-- Restart a ray at a point in the interior. Translation of affine time lets
us use the forward integral-curve result even at negative parameters. -/
private theorem shifted_ray (hx : x ∈ schwarzschildInterior M) (s : ℝ) {l : ℝ}
    (hl : l ∈ Ioo (x 1 - 2 * M) (x 1)) :
    let γ := schwarzschildRadialNullCurve M s x
    γ l ∈ schwarzschildInterior M ∧ HasDerivAt γ (schwarzschildNull M s (γ l)) l := by
  intro γ
  have hy : γ l ∈ schwarzschildInterior M := by
    change 0 < x 1 - l ∧ x 1 - l < 2 * M ∧ Real.sin (x 2) ≠ 0
    exact ⟨sub_pos.mpr hl.2, by linarith [hl.1], hx.2.2⟩
  let δ := schwarzschildRadialNullCurve M s (γ l)
  have hd : HasDerivAt δ (schwarzschildNull M s (γ l)) (l - l) := by
    have h := (schwarzschildRadialNullCurve_integral (s := s) hy hy.1 0 ⟨le_rfl, le_rfl⟩).2
    rw [schwarzschildRadialNullCurve_zero M s (γ l) (by linarith [hy.2.1])] at h
    rwa [sub_self]
  have he : γ =ᶠ[𝓝 l] fun u => δ (u - l) := by
    filter_upwards [Ioi_mem_nhds hl.1] with u hu
    have ha : 2 * M - x 1 ≠ 0 := by linarith [hx.2.1]
    have hb : 2 * M - x 1 + l ≠ 0 := by linarith [hl.1]
    have hc : 2 * M - x 1 + u ≠ 0 := by linarith [show x 1 - 2 * M < u from hu]
    ext i
    fin_cases i <;> simp [δ, γ, schwarzschildRadialNullCurve]
    rw [show 2 * M - (x 1 - l) + (u - l) = 2 * M - x 1 + u by ring,
      show 2 * M - (x 1 - l) = 2 * M - x 1 + l by ring,
      Real.log_div hc ha, Real.log_div hb ha, Real.log_div hc hb]
    ring
  have hs : HasDerivAt (fun u : ℝ => u - l) 1 l := (hasDerivAt_id' l).sub_const l
  refine ⟨hy, HasDerivAt.congr_of_eventuallyEq ?_ he⟩
  simpa [Function.comp_def] using hd.scomp (h := fun u : ℝ => u - l) l hs

/-- The two radial lifts from an interior sphere yield actual affine null
geodesics on the full interior interval, which includes affine time zero. -/
theorem null_ray_geodesic (hx : x ∈ schwarzschildInterior M) (hs : s ^ 2 = 1) :
    let γ := schwarzschildRadialNullCurve M s x
    (schwarzschild M).IsGeodesic γ (Ioo (x 1 - 2 * M) (x 1)) ∧
      ∀ l ∈ Ioo (x 1 - 2 * M) (x 1), (schwarzschild M).IsNull (γ l) (deriv γ l) ∧ deriv γ l ≠ 0 := by
  apply (schwarzschildNull_isTwistFreeAffineNull hs).integral_geodesic isOpen_Ioo
  intro l hl
  obtain ⟨hy, hd⟩ := shifted_ray hx s hl
  exact ⟨mem_schwarzschildDomain_of_interior hy, hd⟩

/-- Curvature diverges in finite affine time along both radial null families. -/
theorem null_ray_curvature (hx : x ∈ schwarzschildInterior M) (s : ℝ) :
    Tendsto (fun l => (schwarzschild M).kretschmann (schwarzschildRadialNullCurve M s x l))
      (𝓝[<] (x 1)) atTop := by
  have hM : 0 < M := by linarith [hx.1, hx.2.1]
  have h : Tendsto (fun l : ℝ => x 1 - l) (𝓝[<] (x 1)) (𝓝 0) := by
    have ht : Tendsto (fun l : ℝ => l) (𝓝[<] (x 1)) (𝓝 (x 1)) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x 1)).sub ht
  refine tendsto_atTop.2 fun b => ?_
  have hb : Tendsto (fun l => b * (x 1 - l) ^ 6) (𝓝[<] (x 1)) (𝓝 0) := by
    simpa using (h.pow 6).const_mul b
  have hpos : 0 < 48 * M ^ 2 := by positivity
  filter_upwards [Ioo_mem_nhdsLT hx.1, hb.eventually (gt_mem_nhds hpos)] with l hl hlt
  have hγ := (schwarzschildRadialNullCurve_integral (s := s) hx hl.2 l ⟨hl.1.le, le_rfl⟩).1
  rw [schwarzschild_kretschmann (mem_schwarzschildDomain_of_interior hγ)]
  exact (le_div_iff₀ (pow_pos hγ.1 6)).2 (le_of_lt hlt)

/-- No regular target preserving the curvature scalar on the interior has an
endpoint for the ray. The target need not use the Schwarzschild coordinates. -/
theorem null_ray_no_endpoint (hx : x ∈ schwarzschildInterior M) (s : ℝ)
    {Y : Type*} [TopologicalSpace Y] (e : (Fin 4 → ℝ) → Y) (K : Y → ℝ)
    (hK : Continuous K) (he : ∀ z ∈ schwarzschildInterior M,
      K (e z) = (schwarzschild M).kretschmann z) (y : Y) :
    ¬ Tendsto (fun l => e (schwarzschildRadialNullCurve M s x l)) (𝓝[<] (x 1)) (𝓝 y) := by
  intro hy
  have hfin : Tendsto (fun l => (schwarzschild M).kretschmann
      (schwarzschildRadialNullCurve M s x l)) (𝓝[<] (x 1)) (𝓝 (K y)) := by
    apply (hK.continuousAt.tendsto.comp hy).congr'
    filter_upwards [Ioo_mem_nhdsLT hx.1] with l hl
    exact he _ (schwarzschildRadialNullCurve_integral (s := s) hx hl.2 l ⟨hl.1.le, le_rfl⟩).1
  exact not_tendsto_nhds_of_tendsto_atTop (null_ray_curvature hx s) _ hfin

end RoundSphere

end PseudoRiemannian
