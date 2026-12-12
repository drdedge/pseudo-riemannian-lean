import PseudoRiemannian.Examples.KruskalCore
import PseudoRiemannian.Solutions.Schwarzschild

/-! # Vacuum on the Kruskal domain, including the horizons and the polar axis -/

noncomputable section

namespace PseudoRiemannian.Penrose.KruskalWitness

open PseudoRiemannian PseudoRiemannian.Penrose PseudoRiemannian.Penrose.C4Metric
open Bundle Set Filter Topology
open scoped ContDiff Manifold Matrix

local notation "V" => (Fin 4 → ℝ)

/-! ## The identity chart of `KM` -/

theorem chartAt_target (p : KM) : (chartAt V p).target = dom := by
  ext x
  change x ∈ ((OpenPartialHomeomorph.refl V).subtypeRestr (s := KOpens) ⟨p⟩).target ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  simp [KOpens]

theorem chartAt_eq (p q : KM) : chartAt V p = chartAt V q := rfl

theorem chartAt_symm_val (p : KM) {x : V} (hx : x ∈ dom) :
    ((chartAt V p).symm x).1 = x := by
  have h := (OpenPartialHomeomorph.refl V).subtypeRestr_symm_apply
    (U := KOpens) ⟨p⟩ (y := x) (by rw [← chartAt_target p] at hx; exact hx)
  exact h

theorem chartAt_apply (p : KM) : chartAt V p p = p.1 := rfl

theorem coordinateLift_id (p : KM) {x : V} (hx : x ∈ dom) (v : V) :
    coordinateLift (chartAt V p) x v = v := by
  let q : KM := ⟨x, hx⟩
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ, V)) (x := q)
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  have h2 : coordinateLift (chartAt V p) x =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) q).symm (extChartAt 𝓘(ℝ, V) q q) := by
    rfl
  rw [h2, h]
  rfl

/-- Abbreviation for the coordinate metric of `kruskal` in the canonical chart at `p`. -/
abbrev chartG (p : KM) : MetricField 4 :=
  kruskal.chart (chartAt V p) (IsManifold.chart_mem_maximalAtlas p)

/-- Coordinate matrix of `kG`. -/
def kGmat (x : V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => kG x (Pi.single i 1) (Pi.single j 1)

theorem chartG_val (p : KM) {x : V} (hx : x ∈ dom) : (chartG p).val x = kGmat x := by
  ext i j
  have h := kruskal.chart_inner (chartAt V p) (IsManifold.chart_mem_maximalAtlas p) x
    (Pi.single i 1) (Pi.single j 1)
  rw [coordinateLift_id p hx, coordinateLift_id p hx] at h
  change _ = kG ((chartAt V p).symm x).1 (Pi.single i 1) (Pi.single j 1) at h
  rw [chartAt_symm_val p hx] at h
  unfold MetricField.inner at h
  simp [Pi.single_apply] at h
  rw [h]
  rfl

theorem chartG_domain (p : KM) : (chartG p).domain = dom := chartAt_target p

/-- The Kruskal metric in Cartesian coordinates as a coordinate `MetricField`. -/
def KG : MetricField 4 where
  domain := dom
  isOpen_domain := isOpen_dom
  val := kGmat
  symm x _ := by
    ext i j
    exact kG_symm x _ _
  det_ne_zero x hx := by
    rw [← chartG_val ⟨x, hx⟩ hx]
    exact (chartG ⟨x, hx⟩).det_ne_zero x (by rw [chartG_domain]; exact hx)

theorem KG_isSmooth : KG.IsSmooth 4 := by
  intro μ ν x hx
  change x ∈ dom at hx
  have h := kruskal.chart_smooth (chartAt V (⟨x, hx⟩ : KM))
    (IsManifold.chart_mem_maximalAtlas _) μ ν x
    (by show x ∈ (chartAt V (⟨x, hx⟩ : KM)).target; rw [chartAt_target]; exact hx)
  change ContDiffWithinAt ℝ 4 (fun y => (chartG ⟨x, hx⟩).val y μ ν) _ x at h
  rw [chartG_domain] at h
  refine h.congr (fun y hy => ?_) ?_
  · change kGmat y μ ν = _
    rw [chartG_val _ hy]
  · change kGmat x μ ν = _
    rw [chartG_val _ hx]

theorem chartG_ricci (p : KM) {x : V} (hx : x ∈ dom) (μ ν : Fin 4) :
    (chartG p).ricci μ ν x = KG.ricci μ ν x :=
  MetricField.ricci_eq_of_eqOn isOpen_dom hx (fun _ hy => chartG_val p hy) μ ν

/-! ## A bilinear expansion -/

theorem bilin_expand (B : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    B u v = ∑ a, ∑ b, u a * B (Pi.single a 1) (Pi.single b 1) * v b := by
  have hs (w : V) : (∑ i, w i • (Pi.single i (1 : ℝ) : V)) = w := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hs u, ← hs v]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem mat_expand (J : Matrix (Fin 4) (Fin 4) ℝ) (p : V) (μ ν : Fin 4) :
    (Jᵀ * kGmat p * J) μ ν = kG p (fun a => J a μ) (fun b => J b ν) := by
  rw [bilin_expand]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kGmat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `kG` on vectors adapted to the round sphere. -/
theorem kG_sph (p u v : V) (c n1 n2 n3 α β m1 m2 m3 k1 k2 k3 : ℝ) (hc : c ≠ 0)
    (hp1 : p 1 = c * n1) (hp2 : p 2 = c * n2) (hp3 : p 3 = c * n3)
    (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1)
    (hm : n1 * m1 + n2 * m2 + n3 * m3 = 0) (hk : n1 * k1 + n2 * k2 + n3 * k3 = 0)
    (hu1 : u 1 = c * (α * n1 + m1)) (hu2 : u 2 = c * (α * n2 + m2))
    (hu3 : u 3 = c * (α * n3 + m3))
    (hv1 : v 1 = c * (β * n1 + k1)) (hv2 : v 2 = c * (β * n2 + k2))
    (hv3 : v 3 = c * (β * n3 + k3)) :
    kG p u v = -kF p * (u 0 * v 0) + kF p * (α * β) + kr p ^ 2 * (m1 * k1 + m2 * k2 + m3 * k3) := by
  have hr : rho2 p = c ^ 2 := by
    simp only [rho2, hp1, hp2, hp3]
    linear_combination c ^ 2 * hn
  have h1 : p 1 * u 1 + p 2 * u 2 + p 3 * u 3 = c ^ 2 * α := by
    rw [hp1, hp2, hp3, hu1, hu2, hu3]
    linear_combination c ^ 2 * α * hn + c ^ 2 * hm
  have h2 : p 1 * v 1 + p 2 * v 2 + p 3 * v 3 = c ^ 2 * β := by
    rw [hp1, hp2, hp3, hv1, hv2, hv3]
    linear_combination c ^ 2 * β * hn + c ^ 2 * hk
  have h3 : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 =
      c ^ 2 * (α * β + (m1 * k1 + m2 * k2 + m3 * k3)) := by
    rw [hu1, hu2, hu3, hv1, hv2, hv3]
    linear_combination c ^ 2 * (α * β * hn + α * hk + β * hm)
  rw [kG_apply, hr, h1, h2, h3]
  field_simp
  ring

/-! ## The coordinate maps from Schwarzschild charts -/

/-- `(t, r, θ, φ) ↦ (T, e^X n(θ, φ))` with `T = P`, `X = Q`. -/
def Phi (P Q : V → ℝ) (x : V) : V :=
  ![P x, Real.exp (Q x) * Real.sin (x 2) * Real.cos (x 3),
    Real.exp (Q x) * Real.sin (x 2) * Real.sin (x 3), Real.exp (Q x) * Real.cos (x 2)]

theorem rho2_Phi (P Q : V → ℝ) (x : V) : rho2 (Phi P Q x) = Real.exp (Q x) ^ 2 := by
  have h2 := Real.sin_sq_add_cos_sq (x 2)
  have h3 := Real.sin_sq_add_cos_sq (x 3)
  simp only [rho2, Phi, Matrix.cons_val]
  linear_combination (Real.exp (Q x) ^ 2 * Real.sin (x 2) ^ 2) * h3 + Real.exp (Q x) ^ 2 * h2

theorem kX_Phi (P Q : V → ℝ) (x : V) : kX (Phi P Q x) = Q x := by
  rw [kX, rho2_Phi, Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem kw_Phi (P Q : V → ℝ) (x : V) : kw (Phi P Q x) = Q x ^ 2 - P x ^ 2 := by
  rw [kw, kX_Phi]
  rfl

section Jacobian

variable {P Q : V → ℝ} {LP LQ : V →L[ℝ] ℝ} {x : V}

theorem hasFDerivAt_coord (i : Fin 4) (x : V) :
    HasFDerivAt (fun y : V => y i) (ContinuousLinearMap.proj i : V →L[ℝ] ℝ) x :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt

theorem jac_row0 (hP : HasFDerivAt P LP x) (μ : Fin 4) :
    jacobian (Phi P Q) x 0 μ = LP (Pi.single μ 1) := by
  unfold jacobian partialDeriv
  rw [show (fun y => Phi P Q y 0) = P from rfl, hP.fderiv]

theorem jac_row1 (hQ : HasFDerivAt Q LQ x) (μ : Fin 4) :
    jacobian (Phi P Q) x 1 μ = Real.exp (Q x) *
      (LQ (Pi.single μ 1) * (Real.sin (x 2) * Real.cos (x 3)) +
        Real.cos (x 2) * Real.cos (x 3) * (Pi.single μ (1 : ℝ) : V) 2 -
        Real.sin (x 2) * Real.sin (x 3) * (Pi.single μ (1 : ℝ) : V) 3) := by
  have h := (hQ.exp.mul (hasFDerivAt_coord 2 x).sin).mul (hasFDerivAt_coord 3 x).cos
  unfold jacobian partialDeriv
  rw [show (fun y => Phi P Q y 1) =
    fun y => Real.exp (Q y) * Real.sin (y 2) * Real.cos (y 3) from rfl,
    (show HasFDerivAt (fun y => Real.exp (Q y) * Real.sin (y 2) * Real.cos (y 3)) _ x from h).fderiv]
  simp
  ring

theorem jac_row2 (hQ : HasFDerivAt Q LQ x) (μ : Fin 4) :
    jacobian (Phi P Q) x 2 μ = Real.exp (Q x) *
      (LQ (Pi.single μ 1) * (Real.sin (x 2) * Real.sin (x 3)) +
        Real.cos (x 2) * Real.sin (x 3) * (Pi.single μ (1 : ℝ) : V) 2 +
        Real.sin (x 2) * Real.cos (x 3) * (Pi.single μ (1 : ℝ) : V) 3) := by
  have h := (hQ.exp.mul (hasFDerivAt_coord 2 x).sin).mul (hasFDerivAt_coord 3 x).sin
  unfold jacobian partialDeriv
  rw [show (fun y => Phi P Q y 2) =
    fun y => Real.exp (Q y) * Real.sin (y 2) * Real.sin (y 3) from rfl,
    (show HasFDerivAt (fun y => Real.exp (Q y) * Real.sin (y 2) * Real.sin (y 3)) _ x from h).fderiv]
  simp
  ring

theorem jac_row3 (hQ : HasFDerivAt Q LQ x) (μ : Fin 4) :
    jacobian (Phi P Q) x 3 μ = Real.exp (Q x) *
      (LQ (Pi.single μ 1) * Real.cos (x 2) -
        Real.sin (x 2) * (Pi.single μ (1 : ℝ) : V) 2) := by
  have h := hQ.exp.mul (hasFDerivAt_coord 2 x).cos
  unfold jacobian partialDeriv
  rw [show (fun y => Phi P Q y 3) =
    fun y => Real.exp (Q y) * Real.cos (y 2) from rfl,
    (show HasFDerivAt (fun y => Real.exp (Q y) * Real.cos (y 2)) _ x from h).fderiv]
  simp
  ring

/-- The pulled-back metric, entrywise. -/
theorem pullback_entry (hP : HasFDerivAt P LP x) (hQ : HasFDerivAt Q LQ x) (μ ν : Fin 4) :
    ((jacobian (Phi P Q) x)ᵀ * kGmat (Phi P Q x) * jacobian (Phi P Q) x) μ ν =
      -kF (Phi P Q x) * (LP (Pi.single μ 1) * LP (Pi.single ν 1)) +
        kF (Phi P Q x) * (LQ (Pi.single μ 1) * LQ (Pi.single ν 1)) +
        kr (Phi P Q x) ^ 2 *
          ((Pi.single μ (1 : ℝ) : V) 2 * (Pi.single ν (1 : ℝ) : V) 2 +
            Real.sin (x 2) ^ 2 * ((Pi.single μ (1 : ℝ) : V) 3 * (Pi.single ν (1 : ℝ) : V) 3)) := by
  rw [mat_expand]
  set s2 := Real.sin (x 2)
  set c2 := Real.cos (x 2)
  set s3 := Real.sin (x 3)
  set c3 := Real.cos (x 3)
  set a := (Pi.single μ (1 : ℝ) : V) 2
  set b := (Pi.single μ (1 : ℝ) : V) 3
  set a' := (Pi.single ν (1 : ℝ) : V) 2
  set b' := (Pi.single ν (1 : ℝ) : V) 3
  have h2 : s2 ^ 2 + c2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h3 : s3 ^ 2 + c3 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [kG_sph (Phi P Q x) _ _ (Real.exp (Q x)) (s2 * c3) (s2 * s3) c2
    (LQ (Pi.single μ 1)) (LQ (Pi.single ν 1))
    (c2 * c3 * a - s2 * s3 * b) (c2 * s3 * a + s2 * c3 * b) (-s2 * a)
    (c2 * c3 * a' - s2 * s3 * b') (c2 * s3 * a' + s2 * c3 * b') (-s2 * a')
    (Real.exp_pos _).ne'
    (by simp [Phi, s2, c3]; ring) (by simp [Phi, s2, s3]; ring)
    (by simp [Phi, c2])
    (by linear_combination s2 ^ 2 * h3 + h2)
    (by linear_combination s2 * c2 * a * h3) (by linear_combination s2 * c2 * a' * h3)
    (by rw [jac_row1 hQ]; ring) (by rw [jac_row2 hQ]; ring) (by rw [jac_row3 hQ]; ring)
    (by rw [jac_row1 hQ]; ring) (by rw [jac_row2 hQ]; ring) (by rw [jac_row3 hQ]; ring)]
  rw [jac_row0 hP, jac_row0 hP]
  linear_combination kr (Phi P Q x) ^ 2 * (a * a' * h2 + (c2 ^ 2 * a * a' + s2 ^ 2 * b * b') * h3)

end Jacobian

/-! ## Regions of Kruskal covered by Schwarzschild charts -/

/-- A Schwarzschild coordinate patch `(t, r, θ, φ)` mapped into Kruskal by
`T = P`, `X = Q`, `y = e^X n(θ, φ)`. -/
structure Region where
  U : Set V
  isOpen : IsOpen U
  hr : ∀ x ∈ U, 0 < x 1
  hr1 : ∀ x ∈ U, x 1 ≠ 1
  hsin : ∀ x ∈ U, Real.sin (x 2) ≠ 0
  P : V → ℝ
  Q : V → ℝ
  smoothP : ContDiffOn ℝ 3 P U
  smoothQ : ContDiffOn ℝ 3 Q U
  LP : V → V →L[ℝ] ℝ
  LQ : V → V →L[ℝ] ℝ
  hasP : ∀ x ∈ U, HasFDerivAt P (LP x) x
  hasQ : ∀ x ∈ U, HasFDerivAt Q (LQ x) x
  LP2 : ∀ x ∈ U, LP x (Pi.single 2 1) = 0
  LP3 : ∀ x ∈ U, LP x (Pi.single 3 1) = 0
  LQ2 : ∀ x ∈ U, LQ x (Pi.single 2 1) = 0
  LQ3 : ∀ x ∈ U, LQ x (Pi.single 3 1) = 0
  hw : ∀ x ∈ U, Q x ^ 2 - P x ^ 2 = kf (x 1)
  h00 : ∀ x ∈ U, 4 * Real.exp (-x 1) / x 1 *
    (-(LP x (Pi.single 0 1)) ^ 2 + (LQ x (Pi.single 0 1)) ^ 2) = -(1 - 2 * (1 / 2 : ℝ) / x 1)
  h11 : ∀ x ∈ U, 4 * Real.exp (-x 1) / x 1 *
    (-(LP x (Pi.single 1 1)) ^ 2 + (LQ x (Pi.single 1 1)) ^ 2) = (1 - 2 * (1 / 2 : ℝ) / x 1)⁻¹
  h01 : ∀ x ∈ U, -(LP x (Pi.single 0 1) * LP x (Pi.single 1 1)) +
    LQ x (Pi.single 0 1) * LQ x (Pi.single 1 1) = 0

namespace Region

variable (R : Region) {x : V}

theorem mem_schw (hx : x ∈ R.U) : x ∈ schwarzschildDomain (1 / 2) := by
  refine ⟨R.hr x hx, ?_, R.hsin x hx⟩
  have h0 := (R.hr x hx).ne'
  have h1 := R.hr1 x hx
  intro h
  apply h1
  field_simp at h
  linarith

theorem kr_Phi (hx : x ∈ R.U) : kr (Phi R.P R.Q x) = x 1 := by
  rw [kr, kw_Phi, R.hw x hx, rK_kf (R.hr x hx)]

theorem Phi_mem (hx : x ∈ R.U) : Phi R.P R.Q x ∈ dom := by
  refine ⟨by rw [rho2_Phi]; positivity, ?_⟩
  rw [kw_Phi, R.hw x hx]
  exact kf_gt (R.hr x hx)

theorem isometry (hx : x ∈ R.U) :
    (schwarzschild (1 / 2)).val x =
      (jacobian (Phi R.P R.Q) x)ᵀ * KG.val (Phi R.P R.Q x) * jacobian (Phi R.P R.Q) x := by
  ext μ ν
  change _ = ((jacobian (Phi R.P R.Q) x)ᵀ * kGmat (Phi R.P R.Q x) * jacobian (Phi R.P R.Q) x) μ ν
  rw [pullback_entry (R.hasP x hx) (R.hasQ x hx), R.kr_Phi hx]
  have hF : kF (Phi R.P R.Q x) = 4 * Real.exp (-x 1) / x 1 := by
    rw [kF, R.kr_Phi hx]
  rw [hF]
  have h00 := R.h00 x hx
  have h11 := R.h11 x hx
  have h01 := R.h01 x hx
  have e : (2 * (1 / 2 : ℝ) / x 1) = (x 1)⁻¹ := by ring
  rw [e] at h00 h11
  have h2 := R.LP2 x hx
  have h3 := R.LP3 x hx
  have h4 := R.LQ2 x hx
  have h5 := R.LQ3 x hx
  fin_cases μ <;> fin_cases ν <;>
    simp [schwarzschild, DiagonalMetric.toMetricField_val_apply, h2, h3, h4, h5] <;>
    first
    | linear_combination -h00
    | linear_combination (-(4 * Real.exp (-x 1) / x 1)) * h01
    | linear_combination -h11

theorem smooth_Phi : ContDiffOn ℝ 3 (Phi R.P R.Q) R.U := by
  have hP := R.smoothP
  have hQ := R.smoothQ
  refine contDiffOn_pi.mpr fun i => ?_
  fin_cases i
  · exact hP
  · show ContDiffOn ℝ 3 (fun y => Real.exp (R.Q y) * Real.sin (y 2) * Real.cos (y 3)) R.U
    fun_prop
  · show ContDiffOn ℝ 3 (fun y => Real.exp (R.Q y) * Real.sin (y 2) * Real.sin (y 3)) R.U
    fun_prop
  · show ContDiffOn ℝ 3 (fun y => Real.exp (R.Q y) * Real.cos (y 2)) R.U
    fun_prop

/-- The chart transition from the Schwarzschild patch into Cartesian Kruskal. -/
def transition : ChartTransition (schwarzschild (1 / 2)) KG where
  toFun := Phi R.P R.Q
  overlap := R.U
  isOpen_overlap := R.isOpen
  subset_domain _ hx := R.mem_schw hx
  mapsTo _ hx := R.Phi_mem hx
  smooth := R.smooth_Phi
  det_ne_zero x hx := by
    intro h0
    have hd := (schwarzschild (1 / 2)).det_ne_zero x (R.mem_schw hx)
    rw [R.isometry hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at hd
    simp at hd
  isometry _ hx := R.isometry hx

theorem ricci_zero (hx : x ∈ R.U) (μ ν : Fin 4) : KG.ricci μ ν (Phi R.P R.Q x) = 0 := by
  set J := jacobian (Phi R.P R.Q) x with hJ
  let Rm : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun α β => KG.ricci α β (Phi R.P R.Q x)
  have hz : Jᵀ * Rm * J = 0 := by
    ext a b
    have h := R.transition.ricci_eq hx (MetricField.IsSmooth.of_le _ KG_isSmooth (by norm_num)) a b
    rw [schwarzschild_ricci_zero (R.mem_schw hx)] at h
    change 0 = ∑ α, ∑ β, J α a * J β b * KG.ricci α β (Phi R.P R.Q x) at h
    rw [Matrix.zero_apply, h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Rm, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  have hdet : IsUnit J.det := isUnit_iff_ne_zero.mpr (R.transition.det_ne_zero x hx)
  have hdetT : IsUnit Jᵀ.det := by rw [Matrix.det_transpose]; exact hdet
  have hR : Rm = 0 := by
    calc Rm = (Jᵀ⁻¹ * Jᵀ) * Rm * (J * J⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.mul_nonsing_inv _ hdet]; simp
      _ = Jᵀ⁻¹ * (Jᵀ * Rm * J) * J⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz]; simp
  have := congrFun (congrFun hR μ) ν
  simpa [Rm] using this

end Region

/-! ## The exterior regions I (`s = 1`) and III (`s = -1`) -/

section Exterior

variable (s : ℝ)

def extU : Set V := {x | 1 < x 1 ∧ Real.sin (x 2) ≠ 0}

theorem isOpen_extU : IsOpen extU := by
  show IsOpen ({x : V | 1 < x 1} ∩ {x : V | Real.sin (x 2) ≠ 0})
  exact (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)

theorem hasFDerivAt_half (i : Fin 4) (x : V) :
    HasFDerivAt (fun y : V => y i / 2) ((1 / 2 : ℝ) • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)) x := by
  have := ((1 / 2 : ℝ) • (ContinuousLinearMap.proj i : V →L[ℝ] ℝ)).hasFDerivAt (x := x)
  convert this using 1
  funext y
  simp
  ring

def extA (y : V) : ℝ := √(y 1 - 1) * Real.exp (y 1 / 2)
def extP (y : V) : ℝ := s * extA y * Real.sinh (y 0 / 2)
def extQ (y : V) : ℝ := s * extA y * Real.cosh (y 0 / 2)

/-- `dA/dr`. -/
def extA' (y : V) : ℝ :=
  √(y 1 - 1) * Real.exp (y 1 / 2) / 2 + Real.exp (y 1 / 2) / (2 * √(y 1 - 1))

theorem hasFDerivAt_extA {x : V} (hx : x ∈ extU) :
    HasFDerivAt extA (extA' x • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)) x := by
  have h1 : x 1 - 1 ≠ 0 := (sub_pos.mpr hx.1).ne'
  have h := (((hasFDerivAt_coord 1 x).sub_const 1).sqrt h1).mul
    (hasFDerivAt_half 1 x).exp
  refine h.congr_fderiv ?_
  ext v
  simp [extA']
  ring

theorem extA_smooth : ContDiffOn ℝ 3 extA extU := by
  have hsq : ContDiffOn ℝ 3 (fun y : V => √(y 1 - 1)) extU :=
    ContDiffOn.sqrt (by fun_prop) (fun y hy => (sub_pos.mpr hy.1).ne')
  unfold extA
  fun_prop

theorem hasFDerivAt_extP {x : V} (hx : x ∈ extU) :
    HasFDerivAt (extP s) ((s * extA' x * Real.sinh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * extA x * Real.cosh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)) x := by
  have h := ((hasFDerivAt_extA hx).const_mul s).mul (hasFDerivAt_half 0 x).sinh
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

theorem hasFDerivAt_extQ {x : V} (hx : x ∈ extU) :
    HasFDerivAt (extQ s) ((s * extA' x * Real.cosh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * extA x * Real.sinh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)) x := by
  have h := ((hasFDerivAt_extA hx).const_mul s).mul (hasFDerivAt_half 0 x).cosh
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

theorem extA_sq {x : V} (hx : x ∈ extU) : extA x ^ 2 = (x 1 - 1) * Real.exp (x 1) := by
  have hS : √(x 1 - 1) ^ 2 = x 1 - 1 := Real.sq_sqrt (by linarith [hx.1])
  have hE : Real.exp (x 1 / 2) ^ 2 = Real.exp (x 1) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [extA, mul_pow, hS, hE]

theorem extA'_eq {x : V} (hx : x ∈ extU) : extA' x = Real.exp (x 1 / 2) * x 1 / (2 * √(x 1 - 1)) := by
  have hpos : 0 < √(x 1 - 1) := Real.sqrt_pos.mpr (by linarith [hx.1])
  have hS : √(x 1 - 1) ^ 2 = x 1 - 1 := Real.sq_sqrt (by linarith [hx.1])
  rw [extA']
  field_simp
  linear_combination hS

variable (hs : s ^ 2 = 1)
include hs

/-- Exterior region I (`s = 1`) or III (`s = -1`). -/
def extRegion : Region where
  U := extU
  isOpen := isOpen_extU
  hr _ hx := by linarith [hx.1]
  hr1 _ hx := by linarith [hx.1]
  hsin _ hx := hx.2
  P := extP s
  Q := extQ s
  smoothP := by have := extA_smooth; unfold extP; fun_prop
  smoothQ := by have := extA_smooth; unfold extQ; fun_prop
  LP x := (s * extA' x * Real.sinh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * extA x * Real.cosh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
  LQ x := (s * extA' x * Real.cosh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * extA x * Real.sinh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
  hasP _ hx := hasFDerivAt_extP s hx
  hasQ _ hx := hasFDerivAt_extQ s hx
  LP2 _ _ := by simp
  LP3 _ _ := by simp
  LQ2 _ _ := by simp
  LQ3 _ _ := by simp
  hw x hx := by
    have hA := extA_sq hx
    have hch := Real.cosh_sq_sub_sinh_sq (x 0 / 2)
    unfold extP extQ kf
    linear_combination (extA x ^ 2 * (Real.cosh (x 0 / 2) ^ 2 - Real.sinh (x 0 / 2) ^ 2)) * hs
      + extA x ^ 2 * hch + hA
  h00 x hx := by
    have hA := extA_sq hx
    have hch := Real.cosh_sq_sub_sinh_sq (x 0 / 2)
    have hr : 0 < x 1 := by linarith [hx.1]
    have hEm : Real.exp (-x 1) * Real.exp (x 1) = 1 := by rw [← Real.exp_add]; simp
    simp
    field_simp
    linear_combination 4 * Real.exp (-x 1) * extA x ^ 2 *
        (Real.sinh (x 0 / 2) ^ 2 - Real.cosh (x 0 / 2) ^ 2) * hs
      + 4 * Real.exp (-x 1) * (Real.sinh (x 0 / 2) ^ 2 - Real.cosh (x 0 / 2) ^ 2) * hA
      + 4 * (x 1 - 1) * (Real.sinh (x 0 / 2) ^ 2 - Real.cosh (x 0 / 2) ^ 2) * hEm
      - 4 * (x 1 - 1) * hch
  h11 x hx := by
    have hA := extA_sq hx
    have hch := Real.cosh_sq_sub_sinh_sq (x 0 / 2)
    have hr : 0 < x 1 := by linarith [hx.1]
    have hEm : Real.exp (-x 1) * Real.exp (x 1) = 1 := by rw [← Real.exp_add]; simp
    rw [extA'_eq hx]
    simp
    field_simp
    have hS : √(x 1 - 1) ^ 2 = x 1 - 1 := Real.sq_sqrt (by linarith [hx.1])
    have hE : Real.exp (x 1 / 2) ^ 2 = Real.exp (x 1) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hr1 : x 1 - 1 ≠ 0 := by linarith [hx.1]
    rw [hS, hE, div_left_inj₀ hr1]
    linear_combination 4 * Real.exp (-x 1) * Real.exp (x 1) *
        (Real.cosh (x 0 / 2) ^ 2 - Real.sinh (x 0 / 2) ^ 2) * hs
      + 4 * (Real.cosh (x 0 / 2) ^ 2 - Real.sinh (x 0 / 2) ^ 2) * hEm + 4 * hch
  h01 x hx := by
    simp
    ring

end Exterior

/-! ## The interior regions II (`s = 1`) and IV (`s = -1`) -/

section Interior

variable (s : ℝ)

def intU : Set V := {x | 0 < x 1 ∧ x 1 < 1 ∧ Real.sin (x 2) ≠ 0}

theorem isOpen_intU : IsOpen intU := by
  show IsOpen ({x : V | 0 < x 1} ∩ ({x : V | x 1 < 1} ∩ {x : V | Real.sin (x 2) ≠ 0}))
  exact (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt (continuous_apply 1) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))

def intB (y : V) : ℝ := √(1 - y 1) * Real.exp (y 1 / 2)
def intP (y : V) : ℝ := s * intB y * Real.cosh (y 0 / 2)
def intQ (y : V) : ℝ := s * intB y * Real.sinh (y 0 / 2)

/-- `dB/dr`. -/
def intB' (y : V) : ℝ :=
  √(1 - y 1) * Real.exp (y 1 / 2) / 2 - Real.exp (y 1 / 2) / (2 * √(1 - y 1))

theorem hasFDerivAt_intB {x : V} (hx : x ∈ intU) :
    HasFDerivAt intB (intB' x • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)) x := by
  have h1 : 1 - x 1 ≠ 0 := (sub_pos.mpr hx.2.1).ne'
  have h := ((((hasFDerivAt_coord 1 x).const_sub 1)).sqrt h1).mul
    (hasFDerivAt_half 1 x).exp
  refine h.congr_fderiv ?_
  ext v
  simp [intB']
  ring

theorem intB_smooth : ContDiffOn ℝ 3 intB intU := by
  have hsq : ContDiffOn ℝ 3 (fun y : V => √(1 - y 1)) intU :=
    ContDiffOn.sqrt (by fun_prop) (fun y hy => (sub_pos.mpr hy.2.1).ne')
  unfold intB
  fun_prop

theorem hasFDerivAt_intP {x : V} (hx : x ∈ intU) :
    HasFDerivAt (intP s) ((s * intB' x * Real.cosh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * intB x * Real.sinh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)) x := by
  have h := ((hasFDerivAt_intB hx).const_mul s).mul (hasFDerivAt_half 0 x).cosh
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

theorem hasFDerivAt_intQ {x : V} (hx : x ∈ intU) :
    HasFDerivAt (intQ s) ((s * intB' x * Real.sinh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * intB x * Real.cosh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)) x := by
  have h := ((hasFDerivAt_intB hx).const_mul s).mul (hasFDerivAt_half 0 x).sinh
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

theorem intB_sq {x : V} (hx : x ∈ intU) : intB x ^ 2 = (1 - x 1) * Real.exp (x 1) := by
  have hS : √(1 - x 1) ^ 2 = 1 - x 1 := Real.sq_sqrt (by linarith [hx.2.1])
  have hE : Real.exp (x 1 / 2) ^ 2 = Real.exp (x 1) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [intB, mul_pow, hS, hE]

theorem intB'_eq {x : V} (hx : x ∈ intU) :
    intB' x = -(Real.exp (x 1 / 2) * x 1 / (2 * √(1 - x 1))) := by
  have hpos : 0 < √(1 - x 1) := Real.sqrt_pos.mpr (by linarith [hx.2.1])
  have hS : √(1 - x 1) ^ 2 = 1 - x 1 := Real.sq_sqrt (by linarith [hx.2.1])
  rw [intB']
  field_simp
  linear_combination hS

variable (hs : s ^ 2 = 1)
include hs

/-- Interior region II (`s = 1`, future) or IV (`s = -1`, past). -/
def intRegion : Region where
  U := intU
  isOpen := isOpen_intU
  hr _ hx := hx.1
  hr1 _ hx := by linarith [hx.2.1]
  hsin _ hx := hx.2.2
  P := intP s
  Q := intQ s
  smoothP := by have := intB_smooth; unfold intP; fun_prop
  smoothQ := by have := intB_smooth; unfold intQ; fun_prop
  LP x := (s * intB' x * Real.cosh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * intB x * Real.sinh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
  LQ x := (s * intB' x * Real.sinh (x 0 / 2)) • (ContinuousLinearMap.proj 1 : V →L[ℝ] ℝ)
      + (s * intB x * Real.cosh (x 0 / 2) / 2) • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)
  hasP _ hx := hasFDerivAt_intP s hx
  hasQ _ hx := hasFDerivAt_intQ s hx
  LP2 _ _ := by simp
  LP3 _ _ := by simp
  LQ2 _ _ := by simp
  LQ3 _ _ := by simp
  hw x hx := by
    have hB := intB_sq hx
    have hch := Real.cosh_sq_sub_sinh_sq (x 0 / 2)
    unfold intP intQ kf
    linear_combination (intB x ^ 2 * (Real.sinh (x 0 / 2) ^ 2 - Real.cosh (x 0 / 2) ^ 2)) * hs
      - intB x ^ 2 * hch - hB
  h00 x hx := by
    have hB := intB_sq hx
    have hch := Real.cosh_sq_sub_sinh_sq (x 0 / 2)
    have hr : 0 < x 1 := hx.1
    have hEm : Real.exp (-x 1) * Real.exp (x 1) = 1 := by rw [← Real.exp_add]; simp
    simp
    field_simp
    linear_combination 4 * Real.exp (-x 1) * intB x ^ 2 *
        (Real.cosh (x 0 / 2) ^ 2 - Real.sinh (x 0 / 2) ^ 2) * hs
      + 4 * Real.exp (-x 1) * (Real.cosh (x 0 / 2) ^ 2 - Real.sinh (x 0 / 2) ^ 2) * hB
      + 4 * (1 - x 1) * (Real.cosh (x 0 / 2) ^ 2 - Real.sinh (x 0 / 2) ^ 2) * hEm
      + 4 * (1 - x 1) * hch
  h11 x hx := by
    have hB := intB_sq hx
    have hch := Real.cosh_sq_sub_sinh_sq (x 0 / 2)
    have hr : 0 < x 1 := hx.1
    have hEm : Real.exp (-x 1) * Real.exp (x 1) = 1 := by rw [← Real.exp_add]; simp
    rw [intB'_eq hx]
    simp
    field_simp
    have hS : √(1 - x 1) ^ 2 = 1 - x 1 := Real.sq_sqrt (by linarith [hx.2.1])
    have hE : Real.exp (x 1 / 2) ^ 2 = Real.exp (x 1) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hr1 : 1 - x 1 ≠ 0 := by linarith [hx.2.1]
    have hr1' : x 1 - 1 ≠ 0 := by linarith [hx.2.1]
    rw [hS, hE, div_eq_div_iff hr1 hr1']
    linear_combination (x 1 - 1) * (4 * Real.exp (-x 1) * Real.exp (x 1) *
        (Real.sinh (x 0 / 2) ^ 2 - Real.cosh (x 0 / 2) ^ 2) * hs
      + 4 * (Real.sinh (x 0 / 2) ^ 2 - Real.cosh (x 0 / 2) ^ 2) * hEm - 4 * hch)
  h01 x hx := by
    simp
    ring

end Interior

/-! ## Covering the generic points of `dom` -/

theorem angles (p : V) (h1 : p 1 ≠ 0) : ∃ θ φ : ℝ, 0 < Real.sin θ ∧
    √(rho2 p) * Real.sin θ * Real.cos φ = p 1 ∧ √(rho2 p) * Real.sin θ * Real.sin φ = p 2 ∧
    √(rho2 p) * Real.cos θ = p 3 := by
  have hrho : 0 < rho2 p := by unfold rho2; positivity
  set ρ := √(rho2 p) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hrho
  have hρ2 : ρ ^ 2 = rho2 p := Real.sq_sqrt hrho.le
  have hσpos : 0 < p 1 * p 1 + p 2 * p 2 := by nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (p 2)]
  set σ := √(p 1 * p 1 + p 2 * p 2) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr hσpos
  have hσ2 : σ ^ 2 = p 1 * p 1 + p 2 * p 2 := Real.sq_sqrt hσpos.le
  have habs : |p 3| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs, hρdef]
    exact Real.sqrt_le_sqrt (by unfold rho2; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  refine ⟨Real.arccos (p 3 / ρ), Complex.arg ⟨p 1, p 2⟩, ?_⟩
  have hsθ : ρ * Real.sin (Real.arccos (p 3 / ρ)) = σ := by
    rw [Real.sin_arccos]
    have hin : 0 ≤ 1 - (p 3 / ρ) ^ 2 := by
      rw [div_pow, sub_nonneg, div_le_one (by positivity)]
      nlinarith
    rw [show ρ * √(1 - (p 3 / ρ) ^ 2) = √(ρ ^ 2 * (1 - (p 3 / ρ) ^ 2)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le]]
    congr 1
    field_simp
    rw [hρ2]
    unfold rho2
    ring
  have hz : (⟨p 1, p 2⟩ : ℂ) ≠ 0 := by
    intro h
    exact h1 (congrArg Complex.re h)
  have hnorm : ‖(⟨p 1, p 2⟩ : ℂ)‖ = σ := by
    rw [Complex.norm_def, Complex.normSq_mk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hρ.le hneg
    linarith
  · rw [hsθ, Complex.cos_arg hz, hnorm]
    field_simp
  · rw [hsθ, Complex.sin_arg, hnorm]
    field_simp
  · rw [Real.cos_arccos (by rw [le_div_iff₀ hρ]; linarith) (by rw [div_le_one hρ]; linarith)]
    field_simp

theorem ext_time {s T X : ℝ} (hs : s ^ 2 = 1) (hsX : s * |X| = X) (hw : 0 < X ^ 2 - T ^ 2) :
    ∃ t r : ℝ, 1 < r ∧ ∀ θ φ : ℝ,
      extP s ![t, r, θ, φ] = T ∧ extQ s ![t, r, θ, φ] = X := by
  have hw1 : -1 < X ^ 2 - T ^ 2 := by linarith
  set r := rK (X ^ 2 - T ^ 2)
  have hk : kf r = X ^ 2 - T ^ 2 := kf_rK hw1
  have hr1 : 1 < r := by
    have : 0 < (r - 1) * Real.exp r := by rw [← kf]; linarith
    have := (pos_iff_pos_of_mul_pos this).mpr (Real.exp_pos r)
    linarith
  set A := √(r - 1) * Real.exp (r / 2) with hA
  have hApos : 0 < A := mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.exp_pos _)
  have hA2 : A ^ 2 = X ^ 2 - T ^ 2 := by
    rw [hA, mul_pow, Real.sq_sqrt (by linarith), ← hk, kf, sq, ← Real.exp_add]
    ring_nf
  refine ⟨2 * Real.arsinh (s * T / A), r, hr1, fun θ φ => ⟨?_, ?_⟩⟩
  · simp only [extP, extA, Matrix.cons_val]
    rw [← hA, show 2 * Real.arsinh (s * T / A) / 2 = Real.arsinh (s * T / A) by ring,
      Real.sinh_arsinh]
    field_simp
    linear_combination T * hs
  · simp only [extQ, extA, Matrix.cons_val]
    rw [← hA, show 2 * Real.arsinh (s * T / A) / 2 = Real.arsinh (s * T / A) by ring,
      Real.cosh_arsinh]
    have h : A * √(1 + (s * T / A) ^ 2) = |X| := by
      rw [show A * √(1 + (s * T / A) ^ 2) = √(A ^ 2 * (1 + (s * T / A) ^ 2)) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hApos.le]]
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      field_simp
      linear_combination hA2 + T ^ 2 * hs
    rw [mul_assoc, h, hsX]

theorem int_time {s T X : ℝ} (hs : s ^ 2 = 1) (hsT : s * |T| = T) (hw : X ^ 2 - T ^ 2 < 0)
    (hw1 : -1 < X ^ 2 - T ^ 2) :
    ∃ t r : ℝ, 0 < r ∧ r < 1 ∧ ∀ θ φ : ℝ,
      intP s ![t, r, θ, φ] = T ∧ intQ s ![t, r, θ, φ] = X := by
  set r := rK (X ^ 2 - T ^ 2)
  have hk : kf r = X ^ 2 - T ^ 2 := kf_rK hw1
  have hr0 : 0 < r := rK_pos hw1
  have hr1 : r < 1 := by
    have : (r - 1) * Real.exp r < 0 := by rw [← kf]; linarith
    by_contra hc
    push Not at hc
    have := mul_nonneg (sub_nonneg.mpr hc) (Real.exp_pos r).le
    linarith
  set B := √(1 - r) * Real.exp (r / 2) with hB
  have hBpos : 0 < B := mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.exp_pos _)
  have hB2 : B ^ 2 = T ^ 2 - X ^ 2 := by
    rw [hB, mul_pow, Real.sq_sqrt (by linarith), sq (Real.exp _), ← Real.exp_add]
    have : (1 - r) * Real.exp r = -kf r := by unfold kf; ring
    ring_nf
    ring_nf at this
    linear_combination this - hk
  refine ⟨2 * Real.arsinh (s * X / B), r, hr0, hr1, fun θ φ => ⟨?_, ?_⟩⟩
  · simp only [intP, intB, Matrix.cons_val]
    rw [← hB, show 2 * Real.arsinh (s * X / B) / 2 = Real.arsinh (s * X / B) by ring,
      Real.cosh_arsinh]
    have h : B * √(1 + (s * X / B) ^ 2) = |T| := by
      rw [show B * √(1 + (s * X / B) ^ 2) = √(B ^ 2 * (1 + (s * X / B) ^ 2)) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hBpos.le]]
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      field_simp
      linear_combination hB2 + X ^ 2 * hs
    rw [mul_assoc, h, hsT]
  · simp only [intQ, intB, Matrix.cons_val]
    rw [← hB, show 2 * Real.arsinh (s * X / B) / 2 = Real.arsinh (s * X / B) by ring,
      Real.sinh_arsinh]
    field_simp
    linear_combination X * hs

/-- Ricci vanishes at every point of `dom` off the horizons `T = ±X` and off `y¹ = 0`. -/
theorem good_zero {p : V} (hp : p ∈ dom) (h1 : p 1 ≠ 0) (hT : p 0 ^ 2 ≠ kX p ^ 2)
    (μ ν : Fin 4) : KG.ricci μ ν p = 0 := by
  obtain ⟨θ, φ, hsin, e1, e2, e3⟩ := angles p h1
  have hrho : 0 < rho2 p := hp.1
  have hexp : Real.exp (kX p) = √(rho2 p) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hrho, kX]
    ring_nf
  have hw1 : -1 < kX p ^ 2 - p 0 ^ 2 := hp.2
  have key : ∀ (R : Region) (t r : ℝ), ![t, r, θ, φ] ∈ R.U → R.P ![t, r, θ, φ] = p 0 →
      R.Q ![t, r, θ, φ] = kX p → KG.ricci μ ν p = 0 := by
    intro R t r hx hP hQ
    have hΦ : Phi R.P R.Q ![t, r, θ, φ] = p := by
      ext i
      fin_cases i
      · simp [Phi, hP]
      · simp [Phi, hQ, hexp, e1]
      · simp [Phi, hQ, hexp, e2]
      · simp [Phi, hQ, hexp, e3]
    rw [← hΦ]
    exact R.ricci_zero hx μ ν
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hT.symm) with hw | hw
  · rcases le_or_gt 0 (p 0) with h0 | h0
    · obtain ⟨t, r, hr0, hr1, hPQ⟩ :=
        int_time (s := 1) (by norm_num) (by rw [abs_of_nonneg h0]; ring) hw hw1
      exact key (intRegion 1 (by norm_num)) t r ⟨hr0, hr1, hsin.ne'⟩ (hPQ θ φ).1 (hPQ θ φ).2
    · obtain ⟨t, r, hr0, hr1, hPQ⟩ :=
        int_time (s := -1) (by norm_num) (by rw [abs_of_neg h0]; ring) hw hw1
      exact key (intRegion (-1) (by norm_num)) t r ⟨hr0, hr1, hsin.ne'⟩ (hPQ θ φ).1 (hPQ θ φ).2
  · rcases le_or_gt 0 (kX p) with h0 | h0
    · obtain ⟨t, r, hr1, hPQ⟩ :=
        ext_time (s := 1) (by norm_num) (by rw [abs_of_nonneg h0]; ring) hw
      exact key (extRegion 1 (by norm_num)) t r ⟨hr1, hsin.ne'⟩ (hPQ θ φ).1 (hPQ θ φ).2
    · obtain ⟨t, r, hr1, hPQ⟩ :=
        ext_time (s := -1) (by norm_num) (by rw [abs_of_neg h0]; ring) hw
      exact key (extRegion (-1) (by norm_num)) t r ⟨hr1, hsin.ne'⟩ (hPQ θ φ).1 (hPQ θ φ).2

theorem exists_avoid (T c ε : ℝ) (hε : 0 < ε) : ∃ a, 0 < a ∧ a < ε ∧ (T + a) ^ 2 ≠ c ^ 2 := by
  by_contra h
  push Not at h
  have h1 := h (ε / 2) (by linarith) (by linarith)
  have h2 := h (ε / 4) (by linarith) (by linarith)
  have h3 := h (ε / 3) (by linarith) (by linarith)
  have e12 : (ε / 4) * (2 * T + 3 * ε / 4) = 0 := by linear_combination h1 - h2
  have e13 : (ε / 6) * (2 * T + 5 * ε / 6) = 0 := by linear_combination h1 - h3
  rcases mul_eq_zero.mp e12 with h | h
  · linarith
  rcases mul_eq_zero.mp e13 with h' | h'
  · linarith
  linarith

theorem KG_ricci_zero {x : V} (hx : x ∈ dom) (μ ν : Fin 4) : KG.ricci μ ν x = 0 := by
  have hcont : ContinuousOn (KG.ricci μ ν) dom :=
    (KG.contDiffOn_ricci (k := 0) (MetricField.IsSmooth.of_le _ KG_isSmooth (by norm_num))
      μ ν).continuousOn
  by_contra hne
  have hopen : IsOpen (dom ∩ KG.ricci μ ν ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage isOpen_dom isOpen_compl_singleton
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, hne⟩
  -- perturb `y¹` to make it nonzero
  obtain ⟨b, hb0, hbε, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < ε ∧ x 1 + b ≠ 0 := by
    by_cases h : x 1 = 0
    · exact ⟨ε / 2, by linarith, by linarith, by rw [h]; linarith⟩
    · exact ⟨0, le_rfl, hε, by simpa using h⟩
  let y : V := ![x 0, x 1 + b, x 2, x 3]
  obtain ⟨a, ha0, haε, ha⟩ := exists_avoid (x 0) (kX y) ε hε
  let q : V := ![x 0 + a, x 1 + b, x 2, x 3]
  have hq : q ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    fin_cases i <;> simp [q, abs_lt] <;>
      first | linarith | (constructor <;> linarith)
  obtain ⟨hqdom, hqne⟩ := hball hq
  apply hqne
  have hkX : kX q = kX y := by simp [kX, rho2, q, y]
  exact good_zero hqdom (by simpa [q] using hb) (by rw [hkX]; simpa [q] using ha) μ ν

/-- The intrinsic Ricci contraction vanishes on all tangent vectors, including
at the horizons and the angular coordinate singularities. -/
theorem kruskal_ricciAt_zero (p : KM) (v : TangentSpace 𝓘(ℝ, V) p) :
    kruskal.ricciAt p v = 0 := by
  have h0 : ∀ μ ν, (chartG p).ricci μ ν (chartAt V p p) = 0 := fun μ ν => by
    rw [chartAt_apply, chartG_ricci p p.2, KG_ricci_zero p.2]
  show MetricField.contract02 (chartG p).ricci (chartAt V p p) _ _ = 0
  unfold MetricField.contract02
  simp [h0]

theorem kruskal_nullRicci : kruskal.NullRicciConvergence := by
  intro p v _
  exact (kruskal_ricciAt_zero p v).ge

end PseudoRiemannian.Penrose.KruskalWitness
