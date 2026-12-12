import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Smooth exhaustions and positive scalings -/

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace PseudoRiemannian.Penrose

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- A finite dimensional smooth manifold admits a smooth positive function with
compact sublevels. The partition of unity selects a smooth majorant of the first
index of a compact exhaustion containing each point. -/
theorem exists_smooth_exhaustion [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [WeaklyLocallyCompactSpace M] [IsManifold I ∞ M] :
    ∃ ρ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ x, 0 < ρ x) ∧
      ∀ B : ℝ, IsCompact {x | ρ x ≤ B} := by
  let K := CompactExhaustion.choice M
  let s (x : M) : Set ℝ := Ioi (K.find x : ℝ)
  obtain ⟨ρ, hρ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) I (t := s) (fun x => convex_Ioi _) (fun x => by
      obtain ⟨n, hn⟩ := K.exists_mem_nhds x
      refine ⟨(n : ℝ) + 1, ?_⟩
      filter_upwards [hn] with y hy
      have hle : (K.find y : ℝ) ≤ n := by exact_mod_cast K.mem_iff_find_le.mp hy
      show (K.find y : ℝ) < (n : ℝ) + 1
      linarith)
  refine ⟨ρ, fun x => lt_of_le_of_lt (Nat.cast_nonneg _) (hρ x), fun B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine (K.isCompact n).of_isClosed_subset (isClosed_le ρ.contMDiff.continuous continuous_const) ?_
  intro x hx
  have hlt : (K.find x : ℝ) < n := (hρ x).trans_le ((show ρ x ≤ B from hx).trans hn.le)
  exact K.mem_iff_find_le.mpr (by exact_mod_cast hlt.le)

/-- A positive smooth scaling that caps any real scalar rate in absolute value. -/
noncomputable def rateScale (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹

theorem rateScale_pos (u : ℝ) : 0 < rateScale u :=
  inv_pos.mpr (by positivity)

theorem abs_rateScale_mul_le_one (u : ℝ) : |rateScale u * u| ≤ 1 := by
  have hp : 0 < 1 + u ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (rateScale_pos u), rateScale, inv_mul_eq_div, div_le_iff₀ hp, one_mul]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (u + 1 / 2), sq_nonneg (u - 1 / 2)]

theorem contDiff_rateScale {n : WithTop ℕ∞} : ContDiff ℝ n rateScale :=
  ((contDiff_const.add (contDiff_id.pow 2) : ContDiff ℝ n (fun u : ℝ => 1 + u ^ 2))).inv
    (fun u => ne_of_gt (by positivity))

end PseudoRiemannian.Penrose
