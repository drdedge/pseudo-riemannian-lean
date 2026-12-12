import PseudoRiemannian.Matter.EnergyConditions.PenroseVariation
import PseudoRiemannian.Basic.Geodesic

/-!
# Gauss lemma for a family of affine geodesics

For geodesics with a common initial point, the derivative of half the
squared speed is the terminal pairing of velocity with endpoint variation.
The proof uses metric compatibility and torsion freeness along a possibly
singular variation, so it also applies at the diagonal.
-/

namespace PseudoRiemannian.Penrose

open Set Filter Topology
open scoped ContDiff

namespace Variation

variable (F : Variation 2 4) (hF : F.Regular 2) {r u : ℝ}

include hF

private theorem speed_component (hp : ![r,u] ∈ F.domain) (i : Fin 4) :
    F.vel 0 ![r,u] i = curveVel (fun s => F.point ![s,u]) i r := by
  have hd := differentiableAt_of_contDiffOn F.isOpen_domain hp (by norm_num) (hF i)
  exact (hd.hasFDerivAt.comp_hasDerivAt r (col r u)).deriv.symm

private theorem geodesic_acceleration (hp : ![r,u] ∈ F.domain)
    (hg : F.ambient.IsGeodesicAt (fun s => F.point ![s,u]) r) :
    F.D 0 (F.vel 0) ![r,u] = 0 := by
  funext i
  have he : (fun s => F.tangent 0 i ![s,u]) =ᶠ[𝓝 r]
      curveVel (fun s => F.point ![s,u]) i := by
    filter_upwards [(col r u).continuousAt.eventually (F.isOpen_domain.mem_nhds hp)]
      with s hs using F.speed_component hF hs i
  have hd := F.differentiableAt_tangent hp le_rfl hF 0 i
  have hacc : partialDeriv 0 (F.tangent 0 i) ![r,u] =
      curveAcc (fun s => F.point ![s,u]) i r := by
    rw [show curveAcc (fun s => F.point ![s,u]) i r =
        deriv (curveVel (fun s => F.point ![s,u]) i) r by
          simp [curveAcc,iteratedDeriv_succ]; rfl, ← he.deriv_eq]
    exact (hd.hasFDerivAt.comp_hasDerivAt r (col r u)).deriv.symm
  change partialDeriv 0 (F.tangent 0 i) ![r,u] +
    ∑ j, ∑ k, F.ambient.christoffel i j k (F.point ![r,u]) *
      F.vel 0 ![r,u] j * F.vel 0 ![r,u] k = 0
  simp only [hacc,F.speed_component hF hp]
  exact hg i

private theorem energy_row (hg : F.ambient.IsSmooth 1) (hp : ![r,u] ∈ F.domain) :
    HasDerivAt (fun v => F.energy 0 ![r,v]) (partialDeriv 1 (F.energy 0) ![r,u]) u := by
  have hd : DifferentiableAt ℝ (F.energy 0) ![r,u] :=
    (F.pair_diff hp hg (hF.of_le (by norm_num)) (U := F.vel 0) (V := F.vel 0)
      (F.differentiableAt_tangent hp le_rfl hF 0)
      (F.differentiableAt_tangent hp le_rfl hF 0)).const_mul _
  exact hd.hasFDerivAt.comp_hasDerivAt u (row r u)

private theorem boundary_deriv (hg : F.ambient.IsSmooth 1) (hp : ![r,0] ∈ F.domain)
    (hgeo : F.ambient.IsGeodesicAt (fun s => F.point ![s,0]) r) :
    HasDerivAt (fun s => F.pair (F.vel 1) (F.vel 0) ![s,0])
      (partialDeriv 1 (F.energy 0) ![r,0]) r := by
  have h1 : F.Regular 1 := hF.of_le (by norm_num)
  have hv (j : Fin 2) : ∀ i, DifferentiableAt ℝ (fun p => F.vel j p i) ![r,0] :=
    F.differentiableAt_tangent hp le_rfl hF j
  have hd := F.pair_diff hp hg h1 (U := F.vel 1) (V := F.vel 0) (hv 1) (hv 0)
  have he : partialDeriv 0 (F.pair (F.vel 1) (F.vel 0)) ![r,0] =
      partialDeriv 1 (F.energy 0) ![r,0] := by
    rw [F.first_variation hp hg hF, F.pair_deriv hp hg h1 (hv 1) (hv 0)]
    have hz : F.pair (F.vel 1) (F.D 0 (F.vel 0)) ![r,0] = 0 := by
      unfold pair
      rw [F.geodesic_acceleration hF hp hgeo]
      simp [MetricField.inner]
    rw [hz,add_zero]
  rw [← he]
  exact hd.hasFDerivAt.comp_hasDerivAt r (col r 0)

/-- A variation through affine geodesics with fixed initial point. -/
theorem gauss_boundary (hg : F.ambient.IsSmooth 1)
    (hrows : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0:ℝ) 1, ![r,u] ∈ F.domain ∧
      F.ambient.IsGeodesicAt (fun s => F.point ![s,u]) r)
    (hzero : F.vel 1 ![0,0] = 0) :
    HasDerivAt (fun u => F.energy 0 ![1,u]) (F.pair (F.vel 1) (F.vel 0) ![1,0]) 0 := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have haxis := hrows.self_of_nhds
  let k := partialDeriv 1 (F.energy 0) ![1,0]
  have hdiff (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => F.pair (F.vel 1) (F.vel 0) ![s,0]) k r := by
    have he : (fun u => F.energy 0 ![r,u]) =ᶠ[𝓝 (0:ℝ)] (fun u => F.energy 0 ![1,u]) := by
      filter_upwards [hrows] with u hu
      let c := fun s => F.point ![s,u]
      have hc (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (i : Fin 4) :
          ContDiffAt ℝ 2 (fun t => c t i) s := by
        have hcol : ContDiff ℝ 2 (fun t : ℝ => (![t,u] : Fin 2 → ℝ)) := by
          refine contDiff_pi.mpr fun j => ?_
          fin_cases j <;> simp <;> fun_prop
        exact ((hF i).contDiffAt (F.isOpen_domain.mem_nhds (hu s hs).1)).comp s hcol.contDiffAt
      have hgeo : F.ambient.IsGeodesic c (Icc 0 1) :=
        fun s hs => ⟨F.maps (hu s hs).1,(hu s hs).2⟩
      have ht := F.ambient.geodesic_normSq_const (convex_Icc _ _) hg hc hgeo hr h₁
      unfold energy pair MetricField.inner
      simp only [F.speed_component hF (hu r hr).1,F.speed_component hF (hu 1 h₁).1]
      exact congrArg (fun a : ℝ => 1 / 2 * a) ht
    have hd := (F.energy_row hF hg (haxis 1 h₁).1).congr_of_eventuallyEq he
    have hk : partialDeriv 1 (F.energy 0) ![r,0] = k :=
      (F.energy_row hF hg (haxis r hr).1).unique hd
    rw [← hk]
    exact F.boundary_deriv hF hg (haxis r hr).1 (haxis r hr).2
  let f := fun s : ℝ => F.pair (F.vel 1) (F.vel 0) ![s,0] - s * k
  have hconst (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 s := by
    exact ((hdiff s hs).sub ((hasDerivAt_id' s).mul_const k)).congr_deriv (by ring)
  have hle : ‖f 1 - f 0‖ ≤ (0:ℝ) * ‖(1:ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs => by simpa using (hconst s hs).hasFDerivAt.hasFDerivWithinAt)
      (fun _ _ => by simp) (convex_Icc _ _) h₀ h₁
  have hstart : F.pair (F.vel 1) (F.vel 0) ![0,0] = 0 := by
    unfold pair
    rw [hzero]
    simp [MetricField.inner]
  simp only [f,hstart,one_mul,zero_mul,sub_zero,norm_le_zero_iff,sub_eq_zero] at hle
  rw [hle]
  exact F.energy_row hF hg (haxis 1 h₁).1

end Variation

local notation "V" => (Fin 4 → ℝ)
local notation "P" => (Fin 2 → ℝ)

variable {g : MetricField 4} (hg : g.IsSmooth 2) {U : Set V} (hU : IsOpen U)
  {x : V} (c : V → ℝ → V)
  (hreg : ∀ y ∈ U, ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 2 (Function.uncurry c) (y,r))
  (hgeo : ∀ y ∈ U, g.IsGeodesic (c y) (Icc 0 1))
  (hstart : ∀ y ∈ U, c y 0 = x) (hstop : ∀ y ∈ U, c y 1 = y)

include hreg hU in
/-- The terminal velocity of a C² family is continuously differentiable. -/
theorem terminalVelocity_regular {y : V} (hy : y ∈ U) :
    ContDiffAt ℝ 1 (fun z => deriv (c z) 1) y := by
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hd := (hreg y hy 1 h₁).fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)
  have he (z : V) (hz : z ∈ U) : deriv (c z) 1 = fderiv ℝ (Function.uncurry c) (z,1) (0,1) :=
    (((hreg z hz 1 h₁).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 1
        ((hasDerivAt_const (1:ℝ) z).prodMk (hasDerivAt_id' (1:ℝ)))).deriv
  have h := (hd.comp y (contDiffAt_id.prodMk contDiffAt_const)).clm_apply
    (contDiffAt_const (c := ((0,1) : V × ℝ)))
  apply h.congr_of_eventuallyEq
  exact eventuallyEq_of_mem (hU.mem_nhds hy) he

include hg hU hreg hgeo hstart hstop

private theorem gauss_line {y : V} (hy : y ∈ U) (w : V) :
    let l := fun u : ℝ => y + u • w
    HasDerivAt (fun u => g.inner (l u) (deriv (c (l u)) 1) (deriv (c (l u)) 1))
      (2 * g.inner y (deriv (c y) 1) w) 0 := by
  intro l
  have hl : l 0 = y := by simp [l]
  have hline : ContDiff ℝ 2 l := by dsimp [l]; fun_prop
  have hU' : ∀ᶠ u in 𝓝 (0:ℝ), l u ∈ U :=
    hline.continuous.continuousAt.eventually (hU.mem_nhds (hl ▸ hy))
  let f := fun p : P => c (l (p 1)) (p 0)
  let D := {p : P | ContDiffAt ℝ 2 f p ∧ f p ∈ g.domain}
  have hD : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact (hp.1.eventually (by simp)).and (hp.1.continuousAt.eventually
      (g.isOpen_domain.mem_nhds hp.2))
  let F : Variation 2 4 := ⟨g,D,hD,f,fun _ hp => hp.2⟩
  have hF : F.Regular 2 := fun i p hp => (contDiffAt_pi.mp hp.1 i).contDiffWithinAt
  have hmem (u : ℝ) (hu : l u ∈ U) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      ![r,u] ∈ F.domain := by
    have hp : ContDiff ℝ 2 (fun p : P => (l (p 1),p 0)) := by fun_prop
    have hd := (hreg (l u) hu r hr).comp ![r,u] (f := fun p : P => (l (p 1),p 0))
      hp.contDiffAt
    exact ⟨hd,(hgeo _ hu r hr).1⟩
  have hrows : ∀ᶠ u in 𝓝 (0:ℝ), ∀ r ∈ Icc (0:ℝ) 1, ![r,u] ∈ F.domain ∧
      F.ambient.IsGeodesicAt (fun s => F.point ![s,u]) r := by
    filter_upwards [hU'] with u hu r hr using ⟨hmem u hu r hr,(hgeo _ hu r hr).2⟩
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hvel (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => F.point ![r,u]) (F.vel 1 ![r,0]) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have hd := differentiableAt_of_contDiffOn F.isOpen_domain
      (hmem 0 hU'.self_of_nhds r hr) (by norm_num) (hF i)
    exact hd.hasFDerivAt.comp_hasDerivAt 0 (Variation.row r 0)
  have hz : F.vel 1 ![0,0] = 0 := (hvel 0 h₀).unique
    ((hasDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (hU'.mono fun u hu => hstart _ hu))
  have hw : F.vel 1 ![1,0] = w := by
    have hdl : HasDerivAt l w 0 := by
      exact (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add y).congr_deriv (one_smul ℝ w)
    exact (hvel 1 h₁).unique (hdl.congr_of_eventuallyEq (hU'.mono fun u hu => hstop _ hu))
  have hv (u : ℝ) (hu : l u ∈ U) : F.vel 0 ![1,u] = deriv (c (l u)) 1 := by
    have hdc : HasDerivAt (c (l u)) (F.vel 0 ![1,u]) 1 := by
      refine hasDerivAt_pi.mpr fun i => ?_
      have hd' := differentiableAt_of_contDiffOn F.isOpen_domain
        (hmem u hu 1 h₁) (by norm_num) (hF i)
      exact hd'.hasFDerivAt.comp_hasDerivAt 1 (Variation.col 1 u)
    exact hdc.deriv.symm
  have ht := (F.gauss_boundary hF (fun i j => (hg i j).of_le (by norm_num)) hrows hz).const_mul 2
  have he : F.pair (F.vel 1) (F.vel 0) ![1,0] = g.inner y (deriv (c y) 1) w := by
    unfold Variation.pair
    rw [hw,hv 0 hU'.self_of_nhds]
    change g.inner (c (l 0) 1) w (deriv (c (l 0)) 1) = _
    rw [hl,hstop _ hy]
    exact g.inner_symm ((hstop _ hy) ▸ (hgeo _ hy 1 h₁).1) _ _
  rw [he] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [hU'] with u hu
  unfold Variation.energy Variation.pair
  rw [hv _ hu]
  change _ = 2 * (1 / 2 * g.inner (c (l u) 1) _ _)
  rw [hstop _ hu]
  ring

/-- Endpoint Gauss lemma for the signed squared geodesic interval. -/
theorem gaussLemma {η : ℝ → V} {t : ℝ} (ht : η t ∈ U) (hη : DifferentiableAt ℝ η t) :
    HasDerivAt (fun s => g.inner (η s) (deriv (c (η s)) 1) (deriv (c (η s)) 1))
      (2 * g.inner (η t) (deriv (c (η t)) 1) (deriv η t)) t := by
  let E := fun z => g.inner z (deriv (c z) 1) (deriv (c z) 1)
  have hmem := (hgeo _ ht 1 (right_mem_Icc.mpr zero_le_one)).1
  rw [hstop _ ht] at hmem
  have hv := (terminalVelocity_regular hU c hreg ht).differentiableAt one_ne_zero
  have he : DifferentiableAt ℝ E (η t) := by
    unfold E MetricField.inner
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
    exact ((g.differentiableAt_val hmem (by norm_num) hg i j).fun_mul
      (differentiableAt_pi.mp hv i)).fun_mul (differentiableAt_pi.mp hv j)
  let l := fun u : ℝ => η t + u • (deriv η t)
  have hl : HasDerivAt l (deriv η t) 0 := by
    exact (((hasDerivAt_id' (0:ℝ)).smul_const (deriv η t)).const_add (η t)).congr_deriv
      (one_smul ℝ _)
  have he' : HasFDerivAt E (fderiv ℝ E (η t)) (l 0) := by
    rw [show l 0 = η t by simp [l]]
    exact he.hasFDerivAt
  have hd := (he'.comp_hasDerivAt 0 hl).unique
    (gauss_line hg hU c hreg hgeo hstart hstop ht (deriv η t))
  exact (he.hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt).congr_deriv hd

end PseudoRiemannian.Penrose
