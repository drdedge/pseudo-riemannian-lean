import PseudoRiemannian.Matter.EnergyConditions.PenroseJacobi
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariation
import PseudoRiemannian.Matter.EnergyConditions.PenroseScreen

/-!
# The Jacobi system from local geodesic variations

Local variation maps have one affine parameter and two surface parameters.
Parallel orthonormal screens measure the transverse derivatives. The
projections into these screens are required to agree as functions of
affine time on chart overlaps along the chosen generator. We prove the
Jacobi equation for their components and identify the tidal trace with
the intrinsic Ricci contraction.

Existence of such variations without an earlier focal point is a geometric
input. In particular, this file does not infer nonfocality from maximality.
-/

open Set Filter
open scoped Topology

namespace PseudoRiemannian

local notation "V₄" => (Fin 4 → ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ
local notation "U₃" => (Fin 3 → ℝ)

/-- Project the Jacobi operator on a vector perpendicular to k into the
screen. A longitudinal component parallel to k makes no contribution. -/
theorem MetricField.screenTidal_project (g : MetricField 4) {x : V₄}
    (hx : x ∈ g.domain) (hg : g.IsSmooth 2) (k l : V₄) (E : Fin 2 → V₄)
    (hk : g.IsNull x k) (hl : g.IsNull x l) (hkl : g.inner x k l ≠ 0)
    (hkE : ∀ i, g.inner x k (E i) = 0) (hlE : ∀ i, g.inner x l (E i) = 0)
    (hE : ∀ i j, g.inner x (E i) (E j) = if i = j then 1 else 0)
    (W : V₄) (hkW : g.inner x k W = 0) (i : Fin 2) :
    g.screenTidal x k W (E i) =
      ∑ j, g.screenTidal x k (E i) (E j) * g.inner x W (E j) := by
  let Z := g.jacobiVector x k (E i)
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun μ ρ => (∑ ν, g.val x μ ν * W ν) * Z ρ
  have hB (u : V₄) :
      (fun ρ => ∑ μ, u μ * B μ ρ) = (fun ρ => g.inner x u W * Z ρ) := by
    ext ρ
    simp only [B, Matrix.of_apply, MetricField.inner, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have htr : B.trace = g.inner x Z W := by
    simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, MetricField.inner,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hZ : g.inner x Z k = 0 := by
    exact eq_zero_of_neg_eq (g.curvatureOp_skew hx hg (E i) k k k).symm
  rw [g.screenTidal_symm hx hg, show g.screenTidal x k (E i) W = B.trace from htr.symm,
    g.trace_eq_null_screen hx k l E hk hl hkl hkE hlE hE]
  simp only [hB, g.inner_smul_left]
  simp only [hkW, hZ, zero_mul, mul_zero, zero_div, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g.inner_symm hx (E j) W, mul_comm]
  rfl

namespace Penrose
namespace Variation

variable (F : Variation 3 4) {p : U₃}

/-- Commuting two parameter directions in a family of geodesics gives
the Jacobi equation. Affineness is needed on a neighborhood in the
variation, not just on its central curve. -/
theorem jacobi_equation (hp : p ∈ F.domain) (hg : F.ambient.IsSmooth 2)
    (hF : F.Regular 3) (hgeo : ∀ᶠ y in 𝓝 p, F.D 0 (F.vel 0) y = 0)
    (j : Fin 3) :
    F.D 0 (F.D 0 (F.vel j)) p =
      -F.ambient.jacobiVector (F.point p) (F.vel 0 p) (F.vel j p) := by
  have h2 : F.Regular 2 := hF.of_le (by norm_num)
  have aux {U W : U₃ → V₄} (he : U =ᶠ[𝓝 p] W) (i : Fin 3) : F.D i U p = F.D i W p := by
    ext ρ
    unfold D along
    rw [partialDeriv_congr_of_eventuallyEq i (he.mono fun y hy => congrFun hy ρ),
      he.eq_of_nhds]
  have hs : F.D 0 (F.vel j) =ᶠ[𝓝 p] F.D j (F.vel 0) := by
    filter_upwards [F.isOpen_domain.mem_nhds hp] with y hy
    exact funext (F.torsion hy h2 0 j)
  have hz : F.D j (F.D 0 (F.vel 0)) p = 0 := by
    rw [aux (W := fun _ => 0) hgeo]
    ext ρ
    simp [D, along, partialDeriv]
  rw [aux hs]
  ext ρ
  have h : F.D j (F.D 0 (F.vel 0)) p ρ - F.D 0 (F.D j (F.vel 0)) p ρ =
      F.ambient.jacobiVector (F.point p) (F.vel 0 p) (F.vel j p) ρ :=
    F.commutator hp hg h2 (V := F.vel 0) (F.vel_reg hF 0) j 0 ρ
  rw [hz, Pi.zero_apply, zero_sub] at h
  rw [Pi.neg_apply, ← h, neg_neg]

/-- Central parameter line. -/
def axis (r : ℝ) : U₃ := ![r,0,0]

private theorem axis_deriv (r : ℝ) : HasDerivAt axis (Pi.single 0 1) r := by
  refine hasDerivAt_pi.mpr ?_
  intro i
  fin_cases i
  · simpa [axis, Pi.single_apply] using hasDerivAt_id' r
  · simpa [axis, Pi.single_apply] using hasDerivAt_const r (0 : ℝ)
  · simpa [axis, Pi.single_apply] using hasDerivAt_const r (0 : ℝ)

private theorem project_deriv {r : ℝ} (hp : axis r ∈ F.domain)
    (hg : F.ambient.IsSmooth 2) (hF : F.Regular 3) {U E : U₃ → V₄}
    (hU : ∀ ρ, DifferentiableAt ℝ (fun y => U y ρ) (axis r))
    (hE : ∀ ρ, DifferentiableAt ℝ (fun y => E y ρ) (axis r))
    (hpar : F.D 0 E (axis r) = 0) :
    HasDerivAt (fun s => F.pair U E (axis s)) (F.pair (F.D 0 U) E (axis r)) r := by
  have hg1 : F.ambient.IsSmooth 1 := fun μ ν => (hg μ ν).of_le (by norm_num)
  have h1 : F.Regular 1 := hF.of_le (by norm_num)
  have h := (F.pair_diff hp hg1 h1 (U := U) (V := E) hU hE).hasFDerivAt.comp_hasDerivAt r
    (axis_deriv r)
  have he : partialDeriv 0 (F.pair U E) (axis r) = F.pair (F.D 0 U) E (axis r) := by
    rw [F.pair_deriv hp hg1 h1 hU hE 0]
    simp [pair, hpar, MetricField.inner]
  rw [← he]
  exact h

end Variation

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {γ : ℝ → ℝ × X} {J V : ℝ → M₂} {r T θ₀ : ℝ}
  {K : Type*} {N : NullData A K} {a : K}

open Variation

/-- A family of affine geodesics in a chart near one point of the central
curve. A single orthonormal screen at this point and parallel first jets
suffice. The component functions J,V are the same along the entire curve,
so unrelated screen choices at different times cannot reset the ODE.
The transverse variation vectors may include a multiple of the null tangent. -/
structure JacobiPatch (A : SplitAtlas X ι) (γ : ℝ → ℝ × X)
    (J V : ℝ → M₂) (r : ℝ) where
  chart : ι
  inside : γ r ∈ (A.coord chart).source
  F : Variation 3 4
  metric : F.ambient = A.atlas.chart chart
  mem : axis r ∈ F.domain
  regular : F.Regular 3
  central : ∀ᶠ s in 𝓝 r, F.point (axis s) = A.coord chart (γ s)
  affine : ∀ᶠ y in 𝓝 (axis r), F.D 0 (F.vel 0) y = 0
  E : Fin 2 → U₃ → V₄
  diff : ∀ i ρ, DifferentiableAt ℝ (fun y => E i y ρ) (axis r)
  parallel : ∀ i, F.D 0 (E i) (axis r) = 0
  l : V₄
  null : F.ambient.IsNull (F.point (axis r)) l
  transverse : F.ambient.inner (F.point (axis r)) (F.vel 0 (axis r)) l ≠ 0
  screen : ∀ i, F.pair (F.vel 0) (E i) (axis r) = 0
  other : ∀ i, F.ambient.inner (F.point (axis r)) l (E i (axis r)) = 0
  orthonormal : ∀ i j, F.pair (E i) (E j) (axis r) = if i = j then 1 else 0
  orthogonal : ∀ j : Fin 2, F.pair (F.vel 0) (F.vel j.succ) (axis r) = 0
  pos : ∀ᶠ s in 𝓝 r, ∀ i j : Fin 2, J s i j = F.pair (F.vel j.succ) (E i) (axis s)
  vel : ∀ᶠ s in 𝓝 r, ∀ i j : Fin 2, V s i j = F.pair (F.D 0 (F.vel j.succ)) (E i) (axis s)

namespace JacobiPatch

variable (P : JacobiPatch A γ J V r)

private theorem smooth : P.F.ambient.IsSmooth 2 := by
  rw [P.metric]
  exact A.atlas.smooth_chart _

private theorem tangent :
    P.F.vel 0 (axis r) = deriv (A.coord P.chart ∘ γ) r := by
  have h := (P.F.differentiableAt_point P.mem (by norm_num) P.regular).hasFDerivAt.comp_hasDerivAt r
    (Variation.axis_deriv r)
  have hc : A.coord P.chart ∘ γ =ᶠ[𝓝 r] P.F.point ∘ axis := P.central.mono fun _ h => h.symm
  ext i
  have hi := (differentiableAt_of_contDiffOn P.F.isOpen_domain P.mem
    (by norm_num) (P.regular i)).hasFDerivAt.comp_hasDerivAt r (Variation.axis_deriv r)
  have hd := (h.congr_of_eventuallyEq hc).differentiableAt
  have he : (fun s => (A.coord P.chart ∘ γ) s i) =ᶠ[𝓝 r]
      (fun z => P.F.point z i) ∘ axis := hc.mono fun _ hx => congrFun hx i
  exact (hi.congr_of_eventuallyEq he).deriv.symm.trans (hasDerivAt_pi.mp hd.hasDerivAt i).deriv

private theorem null_tangent (h : N.Segment a γ T) (hr : r ∈ Ico 0 T) :
    P.F.ambient.IsNull (P.F.point (axis r)) (P.F.vel 0 (axis r)) := by
  rw [P.metric, P.tangent, P.central.self_of_nhds]
  exact ((h.2.2 r ⟨hr.1, hr.2.le⟩).2 P.chart P.inside).2.2.1

/-- The local tidal matrix is computed from the metric curvature tensor. -/
noncomputable def tidal : M₂ :=
  Matrix.of fun i j => P.F.ambient.screenTidal (P.F.point (axis r))
    (P.F.vel 0 (axis r)) (P.E i (axis r)) (P.E j (axis r))

theorem symmetric : P.tidal 0 1 = P.tidal 1 0 :=
  P.F.ambient.screenTidal_symm (P.F.maps P.mem) P.smooth _ _ _

theorem trace (h : N.Segment a γ T) (hr : r ∈ Ico 0 T) :
    P.tidal 0 0 + P.tidal 1 1 = A.ricciAlong γ r := by
  have he := P.F.ambient.ricci_eq_screenTidal (P.F.maps P.mem) P.smooth (P.F.vel 0 (axis r))
    P.l (fun i => P.E i (axis r)) (P.null_tangent h hr) P.null P.transverse P.screen P.other
    P.orthonormal
  rw [Fin.sum_univ_two] at he
  refine he.symm.trans ?_
  rw [P.metric, P.tangent, P.central.self_of_nhds]
  exact (h.ricciAlong_eq ⟨hr.1, hr.2.le⟩ P.chart P.inside).symm

include P in
theorem velocity (i j : Fin 2) : HasDerivAt (fun s => J s i j) (V r i j) r := by
  rw [P.vel.self_of_nhds i j]
  exact (P.F.project_deriv P.mem P.smooth P.regular (U := P.F.vel j.succ)
    (E := P.E i) (P.F.differentiableAt_tangent P.mem (by norm_num) P.regular j.succ)
    (P.diff i) (P.parallel i)).congr_of_eventuallyEq (P.pos.mono fun _ h => h i j)

theorem acceleration (h : N.Segment a γ T) (hr : r ∈ Ico 0 T) (i j : Fin 2) :
    HasDerivAt (fun s => V s i j) (-((P.tidal * J r) i j)) r := by
  have hd := (P.F.project_deriv P.mem P.smooth P.regular
    (U := P.F.D 0 (P.F.vel j.succ)) (E := P.E i)
    (P.F.dvel_diff P.mem P.smooth P.regular 0 j.succ)
    (P.diff i) (P.parallel i)).congr_of_eventuallyEq
      (f₁ := fun s => V s i j) (P.vel.mono fun _ hv => hv i j)
  have hp := P.F.ambient.screenTidal_project (P.F.maps P.mem) P.smooth (P.F.vel 0 (axis r))
    P.l (fun i => P.E i (axis r)) (P.null_tangent h hr) P.null P.transverse P.screen P.other
    P.orthonormal (P.F.vel j.succ (axis r)) (P.orthogonal j) i
  have hm : (P.tidal * J r) i j = P.F.ambient.screenTidal (P.F.point (axis r))
      (P.F.vel 0 (axis r)) (P.F.vel j.succ (axis r)) (P.E i (axis r)) := by
    rw [hp, Matrix.mul_apply]
    simp only [P.pos.self_of_nhds]
    rfl
  rw [hm]
  unfold pair at hd
  rw [P.F.jacobi_equation P.mem P.smooth P.regular P.affine] at hd
  simpa only [MetricField.screenTidal, MetricField.inner, Pi.neg_apply, mul_neg, neg_mul,
    Finset.sum_neg_distrib] using hd

end JacobiPatch

/-- Nonfocal normal variations in compatible parallel screen coordinates.
Only the initial trace θ₀ and symmetry enter from the initial shape. The
differential equations and tidal trace are consequences of the patches. -/
def SplitAtlas.HasJacobiVariation (A : SplitAtlas X ι) (γ : ℝ → ℝ × X) (T θ₀ : ℝ) : Prop :=
  ∃ J V : ℝ → M₂, J 0 = 1 ∧ V 0 0 1 = V 0 1 0 ∧ V 0 0 0 + V 0 1 1 = θ₀ ∧
    ∀ r ∈ Ico 0 T, (J r).det ≠ 0 ∧ Nonempty (JacobiPatch A γ J V r)

theorem NullData.Segment.screenJacobi (h : N.Segment a γ T)
    (hJ : A.HasJacobiVariation γ T θ₀) : Nonempty (ScreenJacobi (A.ricciAlong γ) T θ₀) := by
  classical
  obtain ⟨J, V, h0, hs, htr, hpatch⟩ := hJ
  let P (r : ℝ) (hr : r ∈ Ico 0 T) := Classical.choice (hpatch r hr).2
  let B (r : ℝ) := if hr : r ∈ Ico 0 T then (P r hr).tidal else 0
  refine ⟨⟨J, V, B, h0, hs, htr, ?_, ?_, ?_, ?_, fun r hr => (hpatch r hr).1⟩⟩
  · intro r hr
    simp only [B, dite_eq_left hr]
    exact (P r hr).symmetric
  · intro r hr
    simp only [B, dite_eq_left hr]
    exact (P r hr).trace h hr
  · exact fun r hr => (P r hr).velocity
  · intro r hr
    simp only [B, dite_eq_left hr]
    exact (P r hr).acceleration h hr

/-- A local, nonfocal family of geodesic variations implies the complete
scalar index inequality. The endpoint may be focal. -/
theorem NullData.Segment.nonnegativeIndex_of_jacobi (h : N.Segment a γ T) (hT : 0 ≤ T)
    (hJ : A.HasJacobiVariation γ T θ₀) : A.NonnegativeIndex γ T θ₀ := by
  obtain ⟨D⟩ := h.screenJacobi hJ
  exact fun _ hf he => D.nonneg_index hT h.continuousOn_ricciAlong hf he

end Penrose
end PseudoRiemannian
