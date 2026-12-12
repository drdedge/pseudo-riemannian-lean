import PseudoRiemannian.Matter.EnergyConditions.ClassicalSpacetime
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The normalized gradient of an intrinsic temporal function

The metric dual of the differential provides a transverse timelike field with
unit temporal speed. Its orthogonal complement is the kernel of the
differential. For a metric of Lorentz signature the restriction to that
kernel is positive definite.
-/

namespace PseudoRiemannian.Penrose.C4Metric

open Bundle
open scoped ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)
local notation "I" => 𝓘(ℝ, V)
local notation "J" => 𝓘(ℝ, ℝ)
local notation "T" => TangentSpace I

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M]
  (g : C4Metric M)

private def algebraicForm (p : M) : LinearMap.BilinForm ℝ (T p) where
  toFun v := (g.form p v).toLinearMap
  map_add' v w := by
    ext z
    simp
  map_smul' c v := by
    ext z
    simp

private theorem algebraicForm_nondegenerate (p : M) : (g.algebraicForm p).Nondegenerate := by
  constructor
  · intro v hv
    apply g.nondegenerate p
    ext w
    simpa [algebraicForm] using hv w
  · intro v hv
    apply g.nondegenerate p
    ext w
    simpa using (g.symm p v w).trans (hv w)

/-- The differential of a real-valued function with codomain the real line. -/
noncomputable abbrev temporalDifferential (τ : M → ℝ) (p : M) : T p →L[ℝ] ℝ :=
  mfderiv I J τ p

/-- The metric dual of the manifold differential of the time function. -/
noncomputable def temporalGradient (τ : M → ℝ) (p : M) : T p :=
  ((g.algebraicForm p).toDual (g.algebraicForm_nondegenerate p)).symm
    (temporalDifferential τ p).toLinearMap

@[simp] theorem form_temporalGradient (τ : M → ℝ) (p : M) (v : T p) :
    g.form p (g.temporalGradient τ p) v = temporalDifferential τ p v :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := g.algebraicForm p)
    (hB := g.algebraicForm_nondegenerate p) (temporalDifferential τ p).toLinearMap v

private noncomputable def chartTemporalGradient (e : OpenPartialHomeomorph M V)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) (τ : M → ℝ) (x : V) : V :=
  (g.chart e he).inv x *ᵥ fun i => fderiv ℝ (τ ∘ e.symm) x (Pi.single i 1)

private theorem chartTemporalGradient_eq (e : OpenPartialHomeomorph M V)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {τ : M → ℝ} (hτ : ContMDiff I J ∞ τ)
    {x : V} (hx : x ∈ e.target) :
    g.chartTemporalGradient e he τ x =
      tangentSectionCoordinates e (g.temporalGradient τ) x := by
  let G := g.chart e he
  let v := tangentSectionCoordinates e (g.temporalGradient τ) x
  have hdiff : fderiv ℝ (τ ∘ e.symm) x =
      (temporalDifferential τ (e.symm x)).comp (coordinateLift e x) := by
    have hm : mfderiv I J (τ ∘ e.symm) x = fderiv ℝ (τ ∘ e.symm) x := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← hm]
    exact mfderiv_comp x ((hτ.mdifferentiable (by simp)) _)
      ((contMDiffAt_symm_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp))
  have hmetric : (fun i => fderiv ℝ (τ ∘ e.symm) x (Pi.single i 1)) = G.val x *ᵥ v := by
    ext i
    have hi : G.inner x (Pi.single i 1) v = (G.val x *ᵥ v) i := by
      unfold MetricField.inner
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mulVec, dotProduct]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [← hi, hdiff, g.chart_inner]
    change temporalDifferential τ (e.symm x) (coordinateLift e x (Pi.single i 1)) =
      g.form (e.symm x) (coordinateLift e x (Pi.single i 1)) (mfderiv I I e.symm x v)
    rw [lift_tangentSectionCoordinates e (g.temporalGradient τ) he hx, g.symm (e.symm x),
      g.form_temporalGradient]
  change G.inv x *ᵥ _ = v
  rw [hmetric, Matrix.mulVec_mulVec, G.inv_mul hx, Matrix.one_mulVec]

/-- The gradient of a smooth real-valued function has the same C4
regularity as the metric. -/
theorem contMDiff_temporalGradient {τ : M → ℝ} (hτ : ContMDiff I J ∞ τ) :
    ContMDiff I (ModelWithCorners.tangent I) 4
      (fun p => (⟨p, g.temporalGradient τ p⟩ : TangentBundle I M)) := by
  intro p
  let e := chartAt V p
  have hp : p ∈ e.source := mem_chart_source V p
  have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hx : e p ∈ e.target := e.map_source hp
  have hs := contMDiffAt_symm_of_mem_maximalAtlas he hx
  have hτe : ContDiffAt ℝ ∞ (τ ∘ e.symm) (e p) := (hτ.contMDiffAt.comp (e p) hs).contDiffAt
  have h4 : ContDiffAt ℝ 4 (g.chartTemporalGradient e he τ) (e p) := by
    apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ 4 (fun y => ∑ j : Fin 4,
      (g.chart e he).inv y i j * fderiv ℝ (τ ∘ e.symm) y (Pi.single j 1)) (e p)
    exact ContDiffAt.sum fun j _ =>
      (((g.chart e he).contDiffOn_inv (g.chart_smooth e he) i j).contDiffAt
        (e.open_target.mem_nhds hx)).mul
          ((hτe.fderiv_right (by simp : (4 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const)
  let f (z : V) : TangentBundle I V := ⟨z, g.chartTemporalGradient e he τ z⟩
  have hf : ContMDiffAt I (ModelWithCorners.tangent I) 4 f (e p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr h4
  have hc : ContMDiffAt I I 4 e p := (contMDiffAt_of_mem_maximalAtlas he hp).of_le (by simp)
  have ht : ContMDiffAt (ModelWithCorners.tangent I) (ModelWithCorners.tangent I) 4
      (tangentMap I I e.symm) (f (e p)) := hs.contMDiffAt_tangentMap (by simp)
  apply (ht.comp p (hf.comp p hc)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  change (⟨q, g.temporalGradient τ q⟩ : TangentBundle I M) =
    ⟨e.symm (e q), mfderiv I I e.symm (e q) (g.chartTemporalGradient e he τ (e q))⟩
  rw [g.chartTemporalGradient_eq e he hτ (e.map_source hq),
    lift_tangentSectionCoordinates e (g.temporalGradient τ) he (e.map_source hq)]
  rw [e.left_inv hq]

/-- A temporal function is smooth with past-directed timelike gradient.
Positivity of its differential on the observer fixes its orientation. -/
def IsTemporal (W : g.TimeOrientation) (τ : M → ℝ) : Prop :=
  ContMDiff I J ∞ τ ∧
    (∀ p, g.form p (g.temporalGradient τ p) (g.temporalGradient τ p) < 0) ∧
    ∀ p, 0 < temporalDifferential τ p (W.field p)

/-- Rescale the gradient so that the time function increases at unit speed. -/
noncomputable def temporalTimeField (τ : M → ℝ) (p : M) : T p :=
  (g.form p (g.temporalGradient τ p) (g.temporalGradient τ p))⁻¹ • g.temporalGradient τ p

/-- The coefficient of minus the squared time differential in the orthogonal
decomposition of the metric. -/
noncomputable def temporalLapseSq (τ : M → ℝ) (p : M) : ℝ :=
  -(g.form p (g.temporalGradient τ p) (g.temporalGradient τ p))⁻¹

variable {g} {W : g.TimeOrientation} {τ : M → ℝ}

theorem temporalLapseSq_pos (hτ : g.IsTemporal W τ) (p : M) :
    0 < g.temporalLapseSq τ p :=
  neg_pos.mpr (inv_lt_zero.mpr (hτ.2.1 p))

theorem form_temporalTimeField (p : M) (v : T p) :
    g.form p (g.temporalTimeField τ p) v = -g.temporalLapseSq τ p * temporalDifferential τ p v := by
  simp [temporalTimeField, temporalLapseSq]

@[simp] theorem mfderiv_temporalTimeField (hτ : g.IsTemporal W τ) (p : M) :
    temporalDifferential τ p (g.temporalTimeField τ p) = 1 := by
  rw [temporalTimeField, map_smul, smul_eq_mul, ← g.form_temporalGradient τ p,
    inv_mul_cancel₀ (hτ.2.1 p).ne]

theorem form_temporalTimeField_self (hτ : g.IsTemporal W τ) (p : M) :
    g.form p (g.temporalTimeField τ p) (g.temporalTimeField τ p) =
      -g.temporalLapseSq τ p := by
  rw [form_temporalTimeField, mfderiv_temporalTimeField hτ, mul_one]

theorem temporalTimeField_futureTimelike (hτ : g.IsTemporal W τ) (p : M) :
    g.form p (g.temporalTimeField τ p) (g.temporalTimeField τ p) < 0 ∧
      g.form p (g.temporalTimeField τ p) (W.field p) < 0 := by
  rw [form_temporalTimeField_self hτ, form_temporalTimeField]
  exact ⟨neg_neg_of_pos (temporalLapseSq_pos hτ p),
    mul_neg_of_neg_of_pos (neg_neg_of_pos (temporalLapseSq_pos hτ p)) (hτ.2.2 p)⟩

theorem mfderiv_surjective_of_isTemporal (hτ : g.IsTemporal W τ) (p : M) :
    Function.Surjective (temporalDifferential τ p) := by
  intro s
  refine ⟨s • g.temporalTimeField τ p, ?_⟩
  rw [map_smul, mfderiv_temporalTimeField hτ, smul_eq_mul, mul_one]

theorem form_temporalTimeField_eq_zero_iff (hτ : g.IsTemporal W τ) (p : M) (v : T p) :
    g.form p (g.temporalTimeField τ p) v = 0 ↔ temporalDifferential τ p v = 0 := by
  rw [form_temporalTimeField, mul_eq_zero]
  simp [(ne_of_gt (temporalLapseSq_pos hτ p))]

/-- The orthogonal projection onto the kernel of the time differential. -/
noncomputable def temporalSpatialPart (g : C4Metric M) (τ : M → ℝ)
    (p : M) (v : T p) : T p :=
  v - temporalDifferential τ p v • g.temporalTimeField τ p

@[simp] theorem mfderiv_temporalSpatialPart (hτ : g.IsTemporal W τ) (p : M) (v : T p) :
    temporalDifferential τ p (g.temporalSpatialPart τ p v) = 0 := by
  simp [temporalSpatialPart, mfderiv_temporalTimeField hτ]

/-- The metric splits into the time component with the squared lapse and
the restriction to vectors tangent to a time level. -/
theorem form_temporal_split (hτ : g.IsTemporal W τ) (p : M) (v w : T p) :
    g.form p v w =
      -g.temporalLapseSq τ p * temporalDifferential τ p v * temporalDifferential τ p w +
        g.form p (g.temporalSpatialPart τ p v) (g.temporalSpatialPart τ p w) := by
  let d := temporalDifferential τ p
  let X := g.temporalTimeField τ p
  have hv : v = d v • X + g.temporalSpatialPart τ p v := by
    simp [d, X, temporalSpatialPart]
  have hw : w = d w • X + g.temporalSpatialPart τ p w := by
    simp [d, X, temporalSpatialPart]
  have ho (u : T p) : g.form p X (g.temporalSpatialPart τ p u) = 0 :=
    (form_temporalTimeField_eq_zero_iff hτ p _).mpr (mfderiv_temporalSpatialPart hτ p u)
  conv_lhs => rw [hv, hw]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, ho, mul_zero, zero_add]
  simp only [g.symm p (g.temporalSpatialPart τ p v) X, ho, add_zero,
    show g.form p X X = _ from form_temporalTimeField_self hτ p]
  change _ = -g.temporalLapseSq τ p * d v * d w + _
  ring

/-- In a Lorentz fibre every nonzero vector orthogonal to a timelike vector
has positive squared length. -/
theorem form_self_pos_of_timelike_orthogonal (hg : LorentzSignature g.form)
    (p : M) {u v : T p} (hu : g.form p u u < 0) (hv : v ≠ 0)
    (huv : g.form p u v = 0) : 0 < g.form p v v := by
  obtain ⟨L, hL⟩ := hg p
  have hdiag (w : T p) :
      g.form p w w = -(L w 0)^2 + ∑ i : Fin 3, (L w i.succ)^2 := by
    rw [hL, Fin.sum_univ_succ]
    simp [pow_two]
  have hu0 : L u 0 ≠ 0 := by
    intro hz
    rw [hdiag, hz, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_add] at hu
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => sq_nonneg (L u i.succ))) hu
  let r := L v 0 / L u 0
  let q := v - r • u
  have hq0 : L q 0 = 0 := by
    simp [q, r, div_mul_cancel₀ _ hu0]
  have hq : q ≠ 0 := by
    intro hz
    have hvu : v = r • u := sub_eq_zero.mp hz
    simp only [hvu, map_smul, smul_eq_mul] at huv
    have hr := (mul_eq_zero.mp huv).resolve_right (ne_of_lt hu)
    exact hv (by simp [hvu, hr])
  have hqs : 0 < g.form p q q := by
    rw [hdiag, hq0, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_add]
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _)
    intro he
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (L q i.succ))).mp he.symm
    apply hq
    apply L.injective
    ext i
    rw [map_zero]
    refine Fin.cases hq0 (fun j => ?_) i
    exact sq_eq_zero_iff.mp (hs j (Finset.mem_univ j))
  have hvu := g.symm p v u |>.trans huv
  have hqg : g.form p q q = g.form p v v + r ^ 2 * g.form p u u := by
    simp only [q, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, huv, hvu, mul_zero, sub_zero]
    ring
  rw [hqg] at hqs
  linarith only [hqs, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hu.le]

/-- The restriction of the metric to the kernel of the time differential
is positive definite. -/
theorem form_self_pos_of_temporal_tangent (hg : LorentzSignature g.form)
    (hτ : g.IsTemporal W τ) (p : M) {v : T p} (hv : v ≠ 0)
    (hd : temporalDifferential τ p v = 0) : 0 < g.form p v v :=
  form_self_pos_of_timelike_orthogonal hg p (temporalTimeField_futureTimelike hτ p).1 hv
    ((form_temporalTimeField_eq_zero_iff hτ p v).mpr hd)

private theorem contMDiff_temporalGradient_sq (hτ : ContMDiff I J ∞ τ) :
    ContMDiff I J 4 (fun p => g.form p (g.temporalGradient τ p) (g.temporalGradient τ p)) := by
  have hG := g.contMDiff_temporalGradient hτ
  intro p
  have h : ContMDiffAt I (ModelWithCorners.prod I J) 4
      (fun q => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q
        (g.form q (g.temporalGradient τ q) (g.temporalGradient τ q))) p :=
    g.smooth.contMDiffAt.clm_bundle_apply₂ (F₁ := V) (F₂ := V) (hG p) (hG p)
  rw [contMDiffAt_totalSpace_iff] at h
  exact h.2

/-- The normalized gradient is a C4 vector field. -/
theorem contMDiff_temporalTimeField (hτ : g.IsTemporal W τ) :
    ContMDiff I (ModelWithCorners.tangent I) 4
      (fun p => (⟨p, g.temporalTimeField τ p⟩ : TangentBundle I M)) := by
  have hG := g.contMDiff_temporalGradient hτ.1
  have hinv := (contMDiff_temporalGradient_sq hτ.1).inv₀ (fun p => (hτ.2.1 p).ne)
  exact hinv.smul_section hG

/-- The squared lapse is C4 and strictly positive. -/
theorem contMDiff_temporalLapseSq (hτ : g.IsTemporal W τ) :
    ContMDiff I J 4 (g.temporalLapseSq τ) :=
  ((contMDiff_temporalGradient_sq hτ.1).inv₀ (fun p => (hτ.2.1 p).ne)).neg

/-- A local integral curve of the normalized time field starts at each point. -/
theorem exists_isMIntegralCurveAt_temporalTimeField (hτ : g.IsTemporal W τ) (p : M) :
    ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurveAt γ (g.temporalTimeField τ) 0 :=
  exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
    ((contMDiff_temporalTimeField hτ).contMDiffAt.of_le (by norm_num))

/-- Along an integral curve of the normalized gradient the time function
has derivative one. -/
theorem hasDerivAt_temporal_timeField (hτ : g.IsTemporal W τ) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (g.temporalTimeField τ)) (t : ℝ) :
    HasDerivAt (τ ∘ γ) 1 t := by
  have h := ((hτ.1.mdifferentiable (by simp)) (γ t)).hasMFDerivAt.comp t (hγ t)
  have hm : HasMFDerivAt J J (τ ∘ γ) t (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) := by
    apply h.congr_mfderiv
    change (temporalDifferential τ (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (g.temporalTimeField τ (γ t))) =
        ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)
    apply ContinuousLinearMap.ext
    intro s
    change temporalDifferential τ (γ t) (s • g.temporalTimeField τ (γ t)) = (s : ℝ) • (1 : ℝ)
    rw [map_smul, mfderiv_temporalTimeField hτ]
  exact hasDerivAt_iff_hasFDerivAt.mpr hm.hasFDerivAt

/-- Time along a global integral curve is the flow parameter plus the
initial value of the time function. -/
theorem temporal_eq_add_of_isMIntegralCurve (hτ : g.IsTemporal W τ) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (g.temporalTimeField τ)) (t : ℝ) :
    τ (γ t) = t + τ (γ 0) := by
  have hd (s : ℝ) : HasDerivAt (fun s => τ (γ s) - s) 0 s := by
    change HasDerivAt ((τ ∘ γ) - id) 0 s
    simpa only [sub_self] using (hasDerivAt_temporal_timeField hτ hγ s).sub (hasDerivAt_id s)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  linarith

end PseudoRiemannian.Penrose.C4Metric
