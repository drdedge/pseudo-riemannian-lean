import PseudoRiemannian.Solutions.Kerr

/-!
# A pair of curvature invariants for Kerr

We compute the left-dual contraction in the oriented Carter frame (lower ε₀₁₂₃ = +1).
The square of this pseudoscalar plus the square of the Kretschmann scalar diverges
on every approach to Σ = 0 inside the chart, for nonzero mass. The Kretschmann
scalar alone can vanish even where the coordinate curvature tensor is nonzero.

The frame components used in the contraction are obtained by evaluating the
coordinate Riemann tensor on the four legs of the frame. No change-of-orientation
or global extension theorem is needed here.
-/

namespace PseudoRiemannian

open scoped Matrix Topology
open Filter

namespace OrthonormalCoframe

variable {n : ℕ} {g : MetricField (n + 1)} {s : ℝ} (e : OrthonormalCoframe n g s)

/-- Evaluate the covariant Riemann tensor on four frame vectors. -/
noncomputable def frameRiemannLower (x : Fin (n + 1) → ℝ) (a b c d : Fin (n + 1)) : ℝ :=
  ∑ α : Fin (n + 1), ∑ β : Fin (n + 1), ∑ μ : Fin (n + 1), ∑ ν : Fin (n + 1),
    e.frame x α a * e.frame x β b * e.frame x μ c * e.frame x ν d *
      g.riemannLower α β μ ν x

private theorem undo_coframe {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (A : Fin (n + 1) → ℝ) (d : Fin (n + 1)) :
    ∑ ν : Fin (n + 1), (∑ j : Fin (n + 1), A j * e.coframe x j ν) * e.frame x ν d =
      A d := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, e.sum_coframe_mul_frame hx]
  simp

/-- A certified expansion of the lowered curvature forms determines all components
of the coordinate curvature tensor on frame vectors. -/
theorem frameRiemannLower_eq_of_curvFormLower {x : Fin (n + 1) → ℝ} (hx : x ∈ g.domain)
    (he : e.IsSmooth 2) (R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℝ)
    (hR : ∀ a b μ ν, e.curvFormLower a b μ ν x =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        R a b i j * e.coframe x i μ * e.coframe x j ν) :
    e.frameRiemannLower x = R := by
  funext a b c d
  unfold frameRiemannLower
  rw [← e.curvFormLower_frame_eq_riemannLower hx he]
  refine Eq.trans ?_ (e.undo_coframe hx (fun i => R a b i d) c)
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hμ : (∑ ν : Fin (n + 1), e.curvFormLower a b μ ν x * e.frame x ν d) =
      ∑ i : Fin (n + 1), R a b i d * e.coframe x i μ := by
    simp_rw [hR, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [Finset.sum_mul] using
      e.undo_coframe hx (fun j => R a b i j * e.coframe x i μ) d
  rw [← hμ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

end OrthonormalCoframe

/-- The left Hodge star on a two-form in an oriented Lorentzian orthonormal basis.
These are the six complementary index pairs for signature (−,+,+,+) and ε₀₁₂₃ = +1.
In particular the time index supplies the minus sign in (⋆R)₂₃ = −R₀₁. -/
noncomputable def lorentzLeftDual
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p q c d : Fin 4) : ℝ :=
  match p, q with
  | 0, 1 => R 2 3 c d
  | 0, 2 => -R 1 3 c d
  | 0, 3 => R 1 2 c d
  | 1, 2 => -R 0 3 c d
  | 1, 3 => R 0 2 c d
  | 2, 3 => -R 0 1 c d
  | 1, 0 => -R 2 3 c d
  | 2, 0 => R 1 3 c d
  | 3, 0 => -R 1 2 c d
  | 2, 1 => R 0 3 c d
  | 3, 1 => -R 0 2 c d
  | 3, 2 => R 0 1 c d
  | _, _ => 0

/-- Full contraction R^{pqcd} (⋆R)_{pqcd} in a Lorentzian orthonormal frame. -/
noncomputable def framePontryagin (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ p : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
      R p q c d * lorentzLeftDual R p q c d

/-- Chern–Pontryagin scalar in the orientation defined by the Carter frame. -/
noncomputable def kerrPontryagin (M a : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  framePontryagin ((kerrCoframe M a).frameRiemannLower x)

/-- Identify the Carter-frame component table with the coordinate curvature
evaluated on the actual frame. -/
theorem kerr_frameRiemannLower_eq (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrCoframe M a).frameRiemannLower x = kerrFrameR M a x :=
  (kerrCoframe M a).frameRiemannLower_eq_of_curvFormLower hx (kerrCoframe_isSmooth M a)
    _ (kerr_curvFormLower_eq M a hx)

private def kerrPontryaginPairEq (M a : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) : Prop :=
    ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
        kerrFrameR M a x p q c d * lorentzLeftDual (kerrFrameR M a x) p q c d =
      (if p = q then (0 : ℝ)
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
        then -16 else -4) * kerrCurvI M a (x 1) (x 2) * kerrCurvJ M a (x 1) (x 2)

private theorem carterSign (i : Fin 4) :
    sigDiag 3 (-1) i = if i = 0 then -1 else 1 := by
  fin_cases i <;> rfl

-- Split the finite contraction by row to keep each proof small.
private theorem kerr_pontryagin_pair_0 (M a : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    kerrPontryaginPairEq M a x 0 q := by
  fin_cases q <;>
    simp [kerrPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, kerrFrameR, kerrFrameRUpper,
      carterSign] <;> ring

private theorem kerr_pontryagin_pair_1 (M a : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    kerrPontryaginPairEq M a x 1 q := by
  fin_cases q <;>
    simp [kerrPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, kerrFrameR, kerrFrameRUpper,
      carterSign] <;> ring

private theorem kerr_pontryagin_pair_2 (M a : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    kerrPontryaginPairEq M a x 2 q := by
  fin_cases q <;>
    simp [kerrPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, kerrFrameR, kerrFrameRUpper,
      carterSign] <;> ring

private theorem kerr_pontryagin_pair_3 (M a : ℝ) (x : Fin 4 → ℝ) (q : Fin 4) :
    kerrPontryaginPairEq M a x 3 q := by
  fin_cases q <;>
    simp [kerrPontryaginPairEq, Fin.sum_univ_four, lorentzLeftDual, kerrFrameR, kerrFrameRUpper,
      carterSign] <;> ring

private theorem kerr_pontryagin_pair (M a : ℝ) (x : Fin 4 → ℝ) (p q : Fin 4) :
    ∑ c : Fin 4, ∑ d : Fin 4,
      sigDiag 3 (-1) p * sigDiag 3 (-1) q * sigDiag 3 (-1) c * sigDiag 3 (-1) d *
        kerrFrameR M a x p q c d * lorentzLeftDual (kerrFrameR M a x) p q c d =
      (if p = q then (0 : ℝ)
      else if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)
        then -16 else -4) * kerrCurvI M a (x 1) (x 2) * kerrCurvJ M a (x 1) (x 2) := by
  fin_cases p
  · exact kerr_pontryagin_pair_0 M a x q
  · exact kerr_pontryagin_pair_1 M a x q
  · exact kerr_pontryagin_pair_2 M a x q
  · exact kerr_pontryagin_pair_3 M a x q

/-- Exact left-dual contraction for Kerr with lower ε₀₁₂₃ = +1. -/
theorem kerr_pontryagin (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    kerrPontryagin M a x = -96 * kerrCurvI M a (x 1) (x 2) *
      kerrCurvJ M a (x 1) (x 2) := by
  unfold kerrPontryagin
  rw [kerr_frameRiemannLower_eq M a hx]
  unfold framePontryagin
  simp_rw [kerr_pontryagin_pair]
  simp only [Fin.sum_univ_four]
  norm_num
  ring

/-- Squared modulus of the two real Carter curvature functions. -/
theorem kerr_curv_modulus_sq (M a r θ : ℝ) (hSigma : 0 < kerrSigma a r θ) :
    kerrCurvI M a r θ ^ 2 + kerrCurvJ M a r θ ^ 2 = M ^ 2 / kerrSigma a r θ ^ 3 := by
  unfold kerrCurvI kerrCurvJ
  field_simp [hSigma.ne']
  unfold kerrSigma
  ring

/-- The signed contraction K in terms of the two Carter curvature functions. -/
theorem kerr_kretschmann_eq_curv (M a : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).kretschmann x =
      48 * (kerrCurvI M a (x 1) (x 2) ^ 2 - kerrCurvJ M a (x 1) (x 2) ^ 2) := by
  rw [kerr_kretschmann M a hx]
  unfold kerrCurvI kerrCurvJ
  have hSigma : 0 < kerrSigma a (x 1) (x 2) := hx.1
  field_simp [hSigma.ne']
  ring

/-- The combination K² + P² is insensitive to cancellations between the electric
and magnetic components of Kerr curvature. -/
theorem kerr_kretschmann_sq_add_pontryagin_sq (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    (kerrMetric M a).kretschmann x ^ 2 + kerrPontryagin M a x ^ 2 =
      2304 * M ^ 4 / kerrSigma a (x 1) (x 2) ^ 6 := by
  rw [kerr_kretschmann_eq_curv M a hx, kerr_pontryagin M a hx]
  calc
    _ = 2304 * (kerrCurvI M a (x 1) (x 2) ^ 2 + kerrCurvJ M a (x 1) (x 2) ^ 2) ^ 2 := by
      ring
    _ = _ := by
      rw [kerr_curv_modulus_sq M a _ _ hx.1]
      ring

/-- Blow-up along every approach to the ring within the chart for nonzero mass.
This is a limit of scalar contractions, with no hypothesis about geodesics. -/
theorem kerr_curvature_tendsto_atTop {M : ℝ} (hM : M ≠ 0) (a : ℝ)
    {ι : Type*} {l : Filter ι} (x : ι → Fin 4 → ℝ)
    (hx : ∀ᶠ i in l, x i ∈ kerrDomain M a)
    (hSigma : Tendsto (fun i => kerrSigma a (x i 1) (x i 2)) l (𝓝 0)) :
    Tendsto (fun i => (kerrMetric M a).kretschmann (x i) ^ 2 + kerrPontryagin M a (x i) ^ 2)
      l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h : Tendsto (fun i => b * kerrSigma a (x i 1) (x i 2) ^ 6) l (𝓝 0) := by
    simpa using (hSigma.pow 6).const_mul b
  have hpos : 0 < 2304 * M ^ 4 := by positivity
  filter_upwards [hx, h.eventually (Iio_mem_nhds hpos)] with i hi hbound
  rw [kerr_kretschmann_sq_add_pontryagin_sq M a hi]
  exact (le_div_iff₀ (pow_pos hi.1 6)).2 (le_of_lt hbound)

/-- Along r = a cos θ, the electric and magnetic contributions to K cancel exactly.
The dual contraction still detects the curvature on this entire locus. -/
theorem kerr_invariants_on_cancellation_locus (M a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) (hr : x 1 = a * Real.cos (x 2)) :
    (kerrMetric M a).kretschmann x = 0 ∧
    kerrPontryagin M a x = 48 * M ^ 2 / kerrSigma a (x 1) (x 2) ^ 3 := by
  have h : kerrCurvI M a (x 1) (x 2) = -kerrCurvJ M a (x 1) (x 2) := by
    unfold kerrCurvI kerrCurvJ
    rw [hr]
    ring
  rw [kerr_kretschmann_eq_curv M a hx, kerr_pontryagin M a hx,
    mul_div_assoc, ← kerr_curv_modulus_sq M a (x 1) (x 2) hx.1, h]
  constructor <;> ring

/-- No point of the nonzero-mass Kerr domain has zero Riemann tensor, even when K = 0. -/
theorem kerr_riemannLower_nonzero {M : ℝ} (hM : M ≠ 0) (a : ℝ) {x : Fin 4 → ℝ}
    (hx : x ∈ kerrDomain M a) :
    ∃ α β μ ν, (kerrMetric M a).riemannLower α β μ ν x ≠ 0 := by
  by_contra! hflat
  have hR : kerrFrameR M a x = 0 := by
    rw [← kerr_frameRiemannLower_eq M a hx]
    funext p q c d
    simp [OrthonormalCoframe.frameRiemannLower, hflat]
  have hI : kerrCurvI M a (x 1) (x 2) = 0 := by
    have h := congrFun (congrFun (congrFun (congrFun hR 0) 2) 0) 2
    simpa [kerrFrameR, kerrFrameRUpper] using h
  have hJ : kerrCurvJ M a (x 1) (x 2) = 0 := by
    have h := congrFun (congrFun (congrFun (congrFun hR 0) 2) 1) 3
    simpa [kerrFrameR, kerrFrameRUpper] using h
  have hmod := kerr_curv_modulus_sq M a (x 1) (x 2) hx.1
  simp only [hI, hJ, zero_pow (by decide : 2 ≠ 0), zero_add] at hmod
  exact (div_ne_zero (pow_ne_zero 2 hM) (pow_ne_zero 3 (ne_of_gt hx.1))) hmod.symm

/-- Exact witness in the inner region, at M = 9/8, a = 1, r = 1/2 and θ = π/3.
Here K vanishes, while P = 486 and the coordinate curvature tensor is nonzero. -/
theorem kerr_zero_kretschmann_nonflat :
    let x : Fin 4 → ℝ := ![0, 1/2, Real.pi / 3, 0]
    x ∈ kerrDomain (9/8) 1 ∧
    (kerrMetric (9/8) 1).kretschmann x = 0 ∧
    kerrPontryagin (9/8) 1 x = 486 ∧
    ∃ α β μ ν, (kerrMetric (9/8) 1).riemannLower α β μ ν x ≠ 0 := by
  intro x
  have hx : x ∈ kerrDomain (9/8) 1 := by
    change 0 < kerrSigma 1 (1/2) (Real.pi / 3) ∧ 0 < kerrDelta (9/8) 1 (1/2) ∧
      Real.sin (Real.pi / 3) ≠ 0
    refine ⟨?_, ?_, ?_⟩
    · norm_num [kerrSigma, Real.cos_pi_div_three]
    · norm_num [kerrDelta]
    · rw [Real.sin_pi_div_three]
      positivity
  refine ⟨hx, ?_, ?_, kerr_riemannLower_nonzero (by norm_num : (9:ℝ)/8 ≠ 0) 1 hx⟩
  · rw [kerr_kretschmann_eq_curv _ _ hx]
    norm_num [x, kerrCurvI, kerrCurvJ, kerrSigma, Real.cos_pi_div_three]
  · rw [kerr_pontryagin _ _ hx]
    norm_num [x, kerrCurvI, kerrCurvJ, kerrSigma, Real.cos_pi_div_three]

end PseudoRiemannian
