import PseudoRiemannian.Matter.EnergyConditions.PenroseVectorScreen

/-! # Energy density of a two-component field in adapted null coordinates -/

namespace PseudoRiemannian.Penrose

open Set Filter
open scoped Topology ContDiff

local notation "V" => (Fin 4 → ℝ)
local notation "B" => (Fin 2 → ℝ)

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {A : SplitAtlas X ι}
  {S : Type*} [TopologicalSpace S] {L : Surface A S}

open scoped Matrix

local notation "V₂" => (Fin 2 → ℝ)

theorem screenLift_smooth (E : Fin 2 → V) {v : ℝ → V₂} {n : WithTop ℕ∞}
    (hv : ContDiff ℝ n v) : ContDiff ℝ n (fun t => screenLift E (v t)) := by
  simp only [screenLift, Fin.sum_univ_two]
  exact ((contDiff_pi.mp hv 0).smul contDiff_const).add
    ((contDiff_pi.mp hv 1).smul contDiff_const)

theorem screenLift_deriv (E : Fin 2 → V) {v : ℝ → V₂} {t : ℝ}
    (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun r => screenLift E (v r)) (screenLift E (deriv v t)) t := by
  simp only [screenLift, Fin.sum_univ_two]
  exact ((hasDerivAt_pi.mp hv.hasDerivAt 0).smul_const (E 0)).add
    ((hasDerivAt_pi.mp hv.hasDerivAt 1).smul_const (E 1))

namespace Surface.InitialNormals.Fermi

variable {I : L.InitialNormals} {a : S × Bool} {γ : ℝ → ℝ × X} {T : ℝ}
  (F : I.Fermi a γ T)

private theorem addL (g : MetricField 4) (x u v w : V) :
    g.inner x (u+v) w = g.inner x u w + g.inner x v w := g.inner_add_left x u v w
private theorem addR (g : MetricField 4) (x u v w : V) :
    g.inner x u (v+w) = g.inner x u v + g.inner x u w := g.inner_add_right x u v w
private theorem mulL (g : MetricField 4) (x : V) (a : ℝ) (u v : V) :
    g.inner x (a • u) v = a * g.inner x u v := g.inner_smul_left x a u v
private theorem mulR (g : MetricField 4) (x : V) (a : ℝ) (u v : V) :
    g.inner x u (a • v) = a * g.inner x u v := g.inner_smul_right x a u v

private theorem inner_along (t : ℝ) (ht : t ∈ Icc 0 T) (y z : V) :
    (A.atlas.chart F.i).inner (F.x + t • F.k) y z = (A.atlas.chart F.i).inner F.x y z := by
  unfold MetricField.inner
  rw [(F.flat t ht).self_of_nhds.1]

theorem lift_perp (t : ℝ) (ht : t ∈ Icc 0 T) (y : V₂) :
    (A.atlas.chart F.i).inner (F.x + t • F.k) (screenLift F.E y) F.k = 0 := by
  rw [F.inner_along t ht]
  simp only [screenLift, Fin.sum_univ_two, addL, mulL, F.perp, mul_zero, add_zero]

theorem lift_inner (t : ℝ) (ht : t ∈ Icc 0 T) (y z : V₂) :
    (A.atlas.chart F.i).inner (F.x + t • F.k) (screenLift F.E y) (screenLift F.E z) =
      y ⬝ᵥ z := by
  rw [F.inner_along t ht]
  simp [screenLift, dotProduct, Fin.sum_univ_two, addL, addR, mulL, mulR, F.ortho]
  ring

private theorem tidal_addL (g : MetricField 4) (x k u v w : V) :
    g.screenTidal x k (u+v) w = g.screenTidal x k u w + g.screenTidal x k v w := by
  have h : g.jacobiVector x k (u+v) = g.jacobiVector x k u + g.jacobiVector x k v := by
    ext μ
    simp only [MetricField.jacobiVector, MetricField.curvatureOp, Pi.add_apply,
      mul_add, add_mul, Finset.sum_add_distrib]
  unfold MetricField.screenTidal
  rw [h,addL]

private theorem tidal_addR (g : MetricField 4) (x k u v w : V) :
    g.screenTidal x k u (v+w) = g.screenTidal x k u v + g.screenTidal x k u w := by
  unfold MetricField.screenTidal
  rw [addR]

theorem lift_tidal (t : ℝ) (_ht : t ∈ Icc 0 T) (y : V₂) :
    (A.atlas.chart F.i).screenTidal (F.x + t • F.k) F.k
      (screenLift F.E y) (screenLift F.E y) = (F.tidalMatrix t *ᵥ y) ⬝ᵥ y := by
  simp only [screenLift, Fin.sum_univ_two, tidal_addL, tidal_addR, MetricField.screenTidal_smul,
    tidalMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  ring

end Surface.InitialNormals.Fermi
end PseudoRiemannian.Penrose
