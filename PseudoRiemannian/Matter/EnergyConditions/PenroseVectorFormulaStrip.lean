import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorFormula
import PseudoRiemannian.Matter.EnergyConditions.PenroseVariationJet

/-!
# Variations with arbitrary screen profile in a null Fermi chart

This specializes the coordinate derivatives of the explicit two-parameter
family to geometric covariant derivatives. The only moving edge is the
specified surface curve when the screen field vanishes at time T and the
longitudinal correction vanishes at both ends.
-/

namespace PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S} {D : L.InitialNormals}
  {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ} (F : D.Fermi a γ T)

/-- Restriction of a coordinate variation to the open inverse image of
the metric domain. The time and variation parameters are independent. -/
noncomputable def vectorStrip (p W : ℝ → V) (b : ℝ → ℝ) (hp : ContDiff ℝ 3 p)
    (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b) : Variation 2 4 where
  ambient := A.atlas.chart F.i
  point := vectorMap F.x F.k F.n T p W b
  domain := (vectorMap F.x F.k F.n T p W b) ⁻¹' (A.atlas.chart F.i).domain
  isOpen_domain := (A.atlas.chart F.i).isOpen_domain.preimage
    (vectorMap_smooth F.x F.k F.n T hp hW hb).continuous
  maps := fun _ h => h

variable {p W : ℝ → V} {b : ℝ → ℝ} {acc : V}
  (hp : ContDiff ℝ 3 p) (hW : ContDiff ℝ 3 W) (hb : ContDiff ℝ 3 b)

theorem vectorStrip_regular : (F.vectorStrip p W b hp hW hb).Regular 3 :=
  fun μ => (contDiff_pi.mp (vectorMap_smooth F.x F.k F.n T hp hW hb) μ).contDiffOn

theorem vectorStrip_central (hx : p 0 = F.x) (t : ℝ) :
    (F.vectorStrip p W b hp hW hb).point ![t,0] = F.x + t • F.k :=
  vectorMap_central F.k F.n T W b hx t

theorem vectorStrip_mem (hx : p 0 = F.x) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ![t,0] ∈ (F.vectorStrip p W b hp hW hb).domain := by
  change (F.vectorStrip p W b hp hW hb).point ![t,0] ∈ (A.atlas.chart F.i).domain
  rw [F.vectorStrip_central hp hW hb hx, ← F.straight t ht, ← A.target]
  exact (A.coord F.i).map_source (F.inside t ht)

theorem vectorStrip_vel (hx : p 0 = F.x) (he : HasDerivAt p (W 0) 0) (t : ℝ) :
    (F.vectorStrip p W b hp hW hb).vel 0 ![t,0] = F.k ∧ (F.vectorStrip p W b hp hW hb).vel 1 ![t,0] = W t :=
  ⟨funext (vectorMap_0 F.k F.n T hp hW hb hx t),
   funext (vectorMap_1 F.x F.k F.n T hp hW hb he t)⟩

theorem vectorStrip_acceleration (hx : p 0 = F.x) (he : HasDerivAt p (W 0) 0)
    (ha : HasDerivAt (deriv p) acc 0) (t : ℝ)
    (hΓ : ∀ α μ ν, (A.atlas.chart F.i).christoffel α μ ν (F.x + t • F.k) = 0) :
    (F.vectorStrip p W b hp hW hb).D 0 ((F.vectorStrip p W b hp hW hb).vel 0) ![t,0] = 0 ∧ (F.vectorStrip p W b hp hW hb).D 0 ((F.vectorStrip p W b hp hW hb).vel 1) ![t,0] = deriv W t ∧
    (F.vectorStrip p W b hp hW hb).D 1 ((F.vectorStrip p W b hp hW hb).vel 1) ![t,0] = (1-t/T) • acc + b t • F.n := by
  have hΓ' : ∀ α μ ν, (F.vectorStrip p W b hp hW hb).ambient.christoffel α μ ν ((F.vectorStrip p W b hp hW hb).point ![t,0]) = 0 := by
    rw [F.vectorStrip_central hp hW hb hx]
    exact hΓ
  have h (i l : Fin 2) (μ : Fin 4) :
      (F.vectorStrip p W b hp hW hb).D i ((F.vectorStrip p W b hp hW hb).vel l) ![t,0] μ =
      partialDeriv i (partialDeriv l (fun y => vectorMap F.x F.k F.n T p W b y μ)) ![t,0] := by
    simp only [Variation.D, Variation.along, hΓ', zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  refine ⟨funext fun μ => ?_, funext fun μ => ?_, funext fun μ => ?_⟩
  · rw [h]
    exact vectorMap_00 F.k F.n T hp hW hb hx t μ
  · rw [h]
    exact vectorMap_01 F.x F.k F.n T hp hW hb he t μ
  · rw [h]
    exact vectorMap_11 F.x F.k F.n T hp hW hb ha t μ

theorem vectorStrip_longitudinal (hx : p 0 = F.x) (he : HasDerivAt p (W 0) 0)
    (ha : HasDerivAt (deriv p) acc 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (F.vectorStrip p W b hp hW hb).longitudinal =ᶠ[𝓝 t] (fun u => (1-u/T) * (A.atlas.chart F.i).inner F.x acc F.k + b u) := by
  filter_upwards [F.flat t ht] with u hu
  unfold Variation.longitudinal Variation.pair
  rw [F.vectorStrip_central hp hW hb hx, (F.vectorStrip_vel hp hW hb hx he u).1,
    (F.vectorStrip_acceleration hp hW hb hx he ha u hu.2).2.2]
  have hp' (v w : V) : (F.vectorStrip p W b hp hW hb).ambient.inner (F.x + u • F.k) v w =
      (A.atlas.chart F.i).inner F.x v w := by
    change (A.atlas.chart F.i).inner _ v w = _
    unfold MetricField.inner
    rw [hu.1]
  rw [hp']
  change (A.atlas.chart F.i).inner F.x
    (fun μ => (1-u/T) * acc μ + b u * F.n μ) F.k = _
  rw [MetricField.inner_add_left, MetricField.inner_smul_left, MetricField.inner_smul_left,
    F.pairing, mul_one]

end PseudoRiemannian.Penrose.Surface.InitialNormals.Fermi
