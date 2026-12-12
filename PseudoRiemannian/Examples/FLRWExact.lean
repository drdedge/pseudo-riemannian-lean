import PseudoRiemannian.Examples.FLRWNormals
import PseudoRiemannian.Examples.FLRWTime

/-! # Explicit affine null rays from the contracting dust sphere -/
noncomputable section
namespace PseudoRiemannian.Penrose.FLRWWitness
open Set Filter Topology TrappedAux
open scoped ContDiff Manifold
local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)

/-- The positive fifth root of the remaining fraction of affine lifetime. -/
def rayRoot (r : ℝ) : ℝ := (1 - 5 * r / 3) ^ ((1 : ℝ) / 5)

theorem rayRoot_pos {r : ℝ} (hr : r < 3 / 5) : 0 < rayRoot r :=
  Real.rpow_pos_of_pos (by linarith) _

private theorem root_regular {r : ℝ} (hr : r < 3 / 5) : ContDiffAt ℝ 2 rayRoot r := by
  have h : ContDiffAt ℝ 2 (fun x : ℝ => 1 - 5 * x / 3) r := by fun_prop
  exact h.rpow_const_of_ne (by linarith)

private theorem root_deriv {r : ℝ} (hr : r < 3 / 5) :
    HasDerivAt rayRoot (-1 / (3 * rayRoot r ^ 4)) r := by
  have hx : 0 < 1 - 5 * r / 3 := by linarith
  have hd : HasDerivAt (fun x : ℝ => 1 - 5 * x / 3) (-(5 / 3)) r := by
    convert (((hasDerivAt_id r).const_mul (5 : ℝ)).div_const 3).const_sub 1 using 1
    all_goals first | rfl | ring
  have he : (1 - 5 * r / 3) ^ ((1 : ℝ) / 5 - 1) = (rayRoot r ^ 4)⁻¹ := by
    unfold rayRoot
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_neg hx.le]
    congr 1
    norm_num
  have hp := hd.rpow_const (p := (1 : ℝ) / 5) (Or.inl hx.ne')
  rw [he] at hp
  convert hp using 1
  · rfl
  · ring

private theorem scale_root {q : ℝ} (hq : 0 < q) :
    sa (-(q ^ 3)) = q ^ 2 ∧ sad (-(q ^ 3)) = -2 / (3 * q) := by
  unfold sa sad
  rw [neg_neg, ← Real.rpow_natCast_mul hq.le, ← Real.rpow_natCast_mul hq.le]
  norm_num [Real.rpow_neg_one]
  ring

private def rayPosition (s : S2) (b : Bool) (r : ℝ) : V :=
  fun i => if i = 0 then -(rayRoot r ^ 3)
    else sphereCoord s i + 3 * (1 - rayRoot r) * (sphereNormal s b : V) i

private theorem rayPosition_mem (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    rayPosition s b r ∈ dom := by
  show rayPosition s b r 0 < 0
  simpa [rayPosition] using pow_pos (rayRoot_pos hr) 3

/-- Inside the affine interval the time is `-q³` and the displacement along
the spatial unit normal is `3(1-q)`. The value outside the interval is arbitrary. -/
def sphereRay (s : S2) (b : Bool) (r : ℝ) : FM :=
  if hr : r < 3 / 5 then ⟨rayPosition s b r, rayPosition_mem s b hr⟩ else embed s

theorem sphereRay_zero (s : S2) (b : Bool) : sphereRay s b 0 = embed s := by
  apply Subtype.ext
  ext i
  rw [sphereRay, dite_eq_left (by norm_num : (0 : ℝ) < 3 / 5)]
  change rayPosition s b 0 i = sphereCoord s i
  by_cases hi : i = 0
  · subst i
    simp [rayPosition, rayRoot, sphereCoord, t₀]
  · simp [rayPosition, rayRoot, hi]

private theorem sphereRay_local (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    (fun x => (sphereRay s b x).1) =ᶠ[𝓝 r] rayPosition s b := by
  filter_upwards [gt_mem_nhds hr] with x hx
  simp [sphereRay, hx]

private theorem sphereRay_regular (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    ContDiffAt ℝ 2 (fun x => (sphereRay s b x).1) r := by
  apply ContDiffAt.congr_of_eventuallyEq _ (sphereRay_local s b hr)
  rw [contDiffAt_pi]
  intro i
  have hc := root_regular hr
  by_cases hi : i = 0
  · simpa [rayPosition, hi] using (hc.pow 3).neg
  · simp only [rayPosition, ite_eq_right hi]
    fun_prop

private def raySpeed (n : V) (q : ℝ) : V :=
  fun i => if i = 0 then 1 / q ^ 2 else n i / q ^ 4

private def rayAccel (n : V) (q : ℝ) : V :=
  fun i => if i = 0 then 2 / (3 * q ^ 7) else 4 * n i / (3 * q ^ 9)

private theorem raySpeed_eq (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) (i : Fin 4) :
    curveVel (fun x => (sphereRay s b x).1) i r =
      raySpeed (sphereNormal s b) (rayRoot r) i := by
  have hq := rayRoot_pos hr
  have hd := root_deriv hr
  have he : (fun x => (sphereRay s b x).1 i) =ᶠ[𝓝 r] fun x => rayPosition s b x i :=
    (sphereRay_local s b hr).mono fun x hx => congrFun hx i
  rw [curveVel, he.deriv_eq]
  by_cases hi : i = 0
  · simp only [rayPosition, raySpeed, ite_eq_left hi]
    erw [(hd.pow 3).neg.deriv]
    norm_num
    field_simp
  · simp only [rayPosition, raySpeed, ite_eq_right hi]
    have hu := (((hd.const_sub 1).const_mul 3).mul_const ((sphereNormal s b : V) i)).const_add
      (sphereCoord s i)
    rw [hu.deriv]
    field_simp

private theorem rayAccel_eq (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) (i : Fin 4) :
    curveAcc (fun x => (sphereRay s b x).1) i r =
      rayAccel (sphereNormal s b) (rayRoot r) i := by
  have hq := rayRoot_pos hr
  have hd := root_deriv hr
  have he : curveVel (fun x => (sphereRay s b x).1) i =ᶠ[𝓝 r]
      fun x => raySpeed (sphereNormal s b) (rayRoot x) i := by
    filter_upwards [gt_mem_nhds hr] with x hx using raySpeed_eq s b hx i
  rw [curveAcc, iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (curveVel (fun x => (sphereRay s b x).1) i) r = _
  rw [he.deriv_eq]
  by_cases hi : i = 0
  · simp only [raySpeed, rayAccel, ite_eq_left hi]
    erw [((hasDerivAt_const r (1 : ℝ)).div (hd.pow 2) (pow_ne_zero 2 hq.ne')).deriv]
    norm_num
    field_simp
  · simp only [raySpeed, rayAccel, ite_eq_right hi]
    erw [((hasDerivAt_const r ((sphereNormal s b : V) i)).div (hd.pow 4) (pow_ne_zero 4 hq.ne')).deriv]
    norm_num
    field_simp

private theorem sphereRay_smooth (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 2 (sphereRay s b) r := by
  have hc := sphereRay_regular s b hr
  rw [contMDiffAt_iff_target]
  exact ⟨tendsto_subtype_rng.mpr hc.continuousAt, hc.contMDiffAt⟩

private theorem sphereNormal_unit (s : S2) (b : Bool) :
    rho2 (sphereNormal s b) = 1 := by
  have h := (sphereNormal_spec s b).1
  change fG (sphereCoord s) (sphereNormal s b) (sphereNormal s b) = 0 at h
  erw [fG_apply, show sphereCoord s 0 = -1 by rfl, sa_neg_one,
    show (sphereNormal s b : V) 0 = 1 from Kv_zero _ _] at h
  unfold rho2
  nlinarith

private theorem ray_equation (n : V) (hn : rho2 n = 1) (q : ℝ) (hq : 0 < q) (l : Fin 4) :
    rayAccel n q l + ∑ i, ∑ j, Γa (q ^ 2) (-2 / (3 * q)) l i j *
      raySpeed n q i * raySpeed n q j = 0 := by
  unfold rho2 at hn
  fin_cases l <;> simp [Fin.sum_univ_four, Γa, cA, cB, raySpeed, rayAccel] <;> field_simp
  all_goals first | ring1 | nlinarith

private theorem ray_tangent (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    mfderiv 𝓘(ℝ, ℝ) I (sphereRay s b) r (1 : ℝ) =
      raySpeed (sphereNormal s b) (rayRoot r) := by
  rw [time_velocity _ _ (sphereRay_smooth s b hr)]
  exact funext (raySpeed_eq s b hr)

theorem sphereRay_velocity (s : S2) (b : Bool) :
    mfderiv 𝓘(ℝ, ℝ) I (sphereRay s b) 0 (1 : ℝ) = sphereNormal s b := by
  erw [ray_tangent s b (by norm_num : (0 : ℝ) < 3 / 5)]
  change raySpeed _ _ = (sphereNormal s b : V)
  ext i
  by_cases hi : i = 0
  · simp [hi, raySpeed, rayRoot, sphereNormal]
  · simp [hi, raySpeed, rayRoot]

theorem sphereRay_time (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    (sphereRay s b r).1 0 = -(rayRoot r ^ 3) := by
  rw [(sphereRay_local s b hr).eq_of_nhds]
  simp [rayPosition]

private theorem chart_equation (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    (chartG (sphereRay s b r)).IsGeodesicAt (fun x => (sphereRay s b x).1) r := by
  let c : ℝ → V := fun x => (sphereRay s b x).1
  have hx : c r ∈ dom := mem_dom _
  have hΓ (l i j : Fin 4) : (chartG (sphereRay s b r)).christoffel l i j (c r) =
      Γa (rayRoot r ^ 2) (-2 / (3 * rayRoot r)) l i j := by
    rw [MetricField.christoffel_eq_of_eqOn (g₂ := FG) isOpen_dom hx
      (fun _ hy => (chartG_val _ hy).trans (FG_val _).symm), chr hx]
    have he : c r 0 = -(rayRoot r ^ 3) := sphereRay_time s b hr
    rw [he, (scale_root (rayRoot_pos hr)).1, (scale_root (rayRoot_pos hr)).2]
  intro l
  dsimp [c] at hΓ
  simp only [raySpeed_eq s b hr, rayAccel_eq s b hr, hΓ]
  exact ray_equation _ (sphereNormal_unit s b) _ (rayRoot_pos hr) l

private theorem ray_null (n : V) (hn : rho2 n = 1) {q : ℝ} (hq : 0 < q)
    {p : V} (hp : p 0 = -(q ^ 3)) :
    fG p (raySpeed n q) (raySpeed n q) = 0 := by
  rw [fG_apply, hp, (scale_root hq).1]
  simp [raySpeed]
  unfold rho2 at hn
  field_simp
  nlinarith

/-- Both radial solutions are future affine null geodesics up to the crunch. -/
theorem sphereRay_geodesic (s : S2) (b : Bool) {r : ℝ} (hr : r < 3 / 5) :
    flrw.FutureNullGeodesicAt W0 (sphereRay s b) r := by
  have hc := sphereRay_smooth s b hr
  refine ⟨hc, ?_, ?_, ?_⟩
  · erw [ray_tangent s b hr]
    exact ray_null _ (sphereNormal_unit s b) (rayRoot_pos hr) (sphereRay_time s b hr)
  · erw [ray_tangent s b hr]
    change fG (sphereRay s b r).1 (raySpeed (sphereNormal s b) (rayRoot r)) e0 < 0
    have hq := rayRoot_pos hr
    simp [fG_apply, raySpeed, e0]
    positivity
  · exact flrw.geodesicAt_change_chart hc.continuousAt (chartAt V (sphereRay s b r))
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source V _)
      (sphereRay_regular s b hr) (chart_equation s b hr)

end PseudoRiemannian.Penrose.FLRWWitness

end
