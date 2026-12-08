import PseudoRiemannian.Matter.EnergyConditions.SingularityWitnesses
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Instantiating the Chart-Level Focusing Theorems on Exact Solutions

The congruence-breakdown theorems of `Singularity.lean`
(`MetricField.timelike_congruence_breakdown_of_sec_4d` and
`MetricField.null_pair_congruence_breakdown_of_nec_4d`) carry many hypotheses: an
`OrthonormalCoframe`, `C^2` regularity, a unit / null geodesic congruence with vanishing
vorticity / closed `k♭`, the field equations and an energy condition. This file checks that such
hypotheses are jointly satisfiable on exact solutions. It first proves domain-guarded wrappers
(`timelike_congruence_breakdown_of_sec_4d_onDomain` and
`null_pair_congruence_breakdown_of_nec_4d_onDomain`, see below) and then discharges every
hypothesis of these *wrappers* for the models below. The
hypotheses of the original theorems themselves are not all discharged: their field-equation and
energy-condition hypotheses (`hE`, `hsec` / `hnec`) also quantify over parameters at which the
curve has left the chart, and those off-domain instances are not proved here.

* **FLRW** with the comoving congruence `u = ∂_t`, a diagonal orthonormal coframe, and a
  perfect fluid solving the Friedmann equations (`Λ = 0`) with `ρ + p ≥ 0`, `ρ + 3 p ≥ 0`
  (`flrw_timelike_congruence_breakdown`), and concretely for the coasting solution `a(t) = -t`,
  `k = 0` (`coastingFLRW_timelike_congruence_breakdown`). The resulting bound `T < -t₀` is strict
  and is only approached, not attained: the comoving worldlines satisfy the interval hypotheses for
  every `T < -t₀` (`coastingFLRW_comoving_worldline`), so the bound is sharp in the limit;
* **Schwarzschild** (`T = 0`, `Λ = 0`) with an orthonormal coframe adapted to the interior
  (`e⁰ ∝ dr` for `r < 2M`) and the radial trapped null pair of `SingularityWitnesses.lean`
  (`schwarzschild_interior_null_pair_breakdown`). Again the bound `T < r₀` is strict and sharp in
  the limit: explicit radial null integral curves exist on `[0, T]` for every `T < r₀`
  (`schwarzschild_interior_null_pair_nonvacuous`).

**What the bounds mean.** In both models the focusing bound coincides with the parameter time at
which the curve leaves the chart: `T < -t₀` is the time for the comoving worldline to reach
`a = 0` (`t → 0`), and `T < r₀` is the affine time for the radial null curve `r(λ) = r₀ - λ` to
reach `r = 0`. So in these examples the theorems carry no focusing information beyond the
(elementary) fact that the integral curves run off the chart at those parameter values; their role
here is to show that the hypotheses of the general theorems can be met, not to locate caustics.

**Domain-guarded variants.** The matter hypotheses of the original theorems are stated for all
`t ≥ 0` along the curve, including parameters where the curve has left the chart and the
curvature expressions have no geometric meaning. A matter model is naturally specified only on
the chart domain, so this file first proves `timelike_congruence_breakdown_of_sec_4d_onDomain`
and `null_pair_congruence_breakdown_of_nec_4d_onDomain`, whose curve hypotheses are only required
at parameters `t ≥ 0` with `γ t ∈ g.domain`. The non-completeness conclusions are derived from the
original theorems (under completeness the curve never leaves the domain, so the guarded hypotheses
imply the original ones); the quantitative bounds come from the interval caustic lemmas
`timelike_caustic_bound_of_sec_4d` / `null_caustic_bound_of_nec_4d` used inside them.

All statements are chart-level: they concern integral curves of the given vector fields inside
the coordinate domain, not geodesic incompleteness of a spacetime. In the coasting example the
comoving curves leave the chart at the crunch `t → 0` (where `a → 0` and `ρ = 3 / (κ² t²) → ∞`);
in Schwarzschild the bound is `T < r₀`, the starting radius, coming from `θ± = -2 / r`.

**Library limitation noted here.** `flrw a k ha` requires a scale factor that is `C^2` on all of
`ℝ`, so the dust solution `a ∝ (t_c - t)^{2/3}` (not differentiable at the crunch) cannot be fed in
directly; the coasting solution is the simplest closed-form contracting solution that is globally
`C^2` and satisfies the SEC (marginally, `ρ + 3 p = 0`) wherever `a ≠ 0`.
-/

namespace PseudoRiemannian

open scoped ContDiff

/-! ### 1. Generic helpers -/

namespace DiagonalMetric

/-- A "permuted diagonal" orthonormal coframe for a diagonal metric: at each point `x`, the frame
covector `e^a` is `c a x` times the coordinate differential `dx^{π x a}` for a pointwise
permutation `π x` of the indices. The permutation lets the timelike frame leg `e⁰` sit on a
coordinate other than `x⁰` (e.g. on `dr` inside a Schwarzschild horizon). No regularity of `c` or
`π` in `x` is required by `OrthonormalCoframe`. -/
noncomputable def permCoframe {n : ℕ} (d : DiagonalMetric (n + 1)) (s : ℝ) (hs : s ^ 2 = 1)
    (π : (Fin (n + 1) → ℝ) → Equiv.Perm (Fin (n + 1)))
    (c : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hc : ∀ x ∈ d.domain, ∀ a, sigDiag n s a * c a x ^ 2 = d.diag (π x a) x)
    (hc0 : ∀ x ∈ d.domain, ∀ a, c a x ≠ 0) :
    OrthonormalCoframe n d.toMetricField s where
  hs := hs
  coframe x := (Matrix.diagonal fun a => c a x).submatrix id (π x).symm
  det_ne_zero x hx := by
    rw [Matrix.det_permute', Matrix.det_diagonal]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun a _ => hc0 x hx a)
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π x).symm) with h | h <;> simp [h]
  metric_eq x hx μ ν := by
    simp only [Matrix.submatrix_apply, id, Matrix.diagonal_apply]
    rw [toMetricField_val_apply, Finset.sum_eq_single ((π x).symm μ)]
    · by_cases h : μ = ν
      · subst h
        simp only [ite_true]
        have key := hc x hx ((π x).symm μ)
        rw [Equiv.apply_symm_apply] at key
        rw [← key]
        ring
      · have h' : ¬ (π x).symm μ = (π x).symm ν := fun e => h ((π x).symm.injective e)
        simp [h, h']
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

end DiagonalMetric

namespace MetricField

variable {n : ℕ}

/-- A congruence whose four-acceleration vanishes at `x` and whose lowered 1-form `u♭` is closed
at `x` (`∂_β u_α = ∂_α u_β`) has vanishing vorticity at `x`. -/
theorem congruenceVorticity_eq_zero_of_closed (g : MetricField n) {u : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ g.domain) (hg : g.IsSmooth 1)
    (hu : ∀ α : Fin n, ContDiffOn ℝ 1 (fun y => u y α) g.domain)
    (hacc : ∀ α : Fin n, g.congruenceAccel u α x = 0)
    (hclosed : ∀ α β : Fin n,
      partialDeriv β (g.lowerVec u α) x = partialDeriv α (g.lowerVec u β) x)
    (α β : Fin n) :
    g.congruenceVorticity u α β x = 0 := by
  have hB : ∀ α β : Fin n, g.velGradLower u α β x =
      partialDeriv β (g.lowerVec u α) x - ∑ σ : Fin n, g.christoffel σ β α x * g.lowerVec u σ x :=
    fun α β => g.velGradLower_eq_partialDeriv_lowerVec hx hg hu α β
  have hAccL : ∀ α : Fin n, g.congruenceAccelLower u α x = 0 := by
    intro α; simp [congruenceAccelLower, hacc]
  have hsym : ∑ σ : Fin n, g.christoffel σ β α x * g.lowerVec u σ x =
      ∑ σ : Fin n, g.christoffel σ α β x * g.lowerVec u σ x :=
    Finset.sum_congr rfl fun σ _ => by rw [g.christoffel_symm hx σ β α]
  unfold congruenceVorticity projVelGradLower
  rw [hAccL α, hAccL β, hB α β, hB β α, hclosed α β, hsym]
  ring

/-- **Domain-guarded timelike congruence breakdown (4D, SEC)**: as
`timelike_congruence_breakdown_of_sec_4d`, but the vorticity, field-equation and SEC hypotheses
are only required at parameters `t ≥ 0` with `γ t ∈ g.domain`. -/
theorem timelike_congruence_breakdown_of_sec_4d_onDomain
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {u : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hu : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun y => u y α) g.domain)
    (hu_unit : ∀ y ∈ g.domain, g.IsUnitTimelike u y)
    (hgeod : ∀ y ∈ g.domain, ∀ α : Fin 4, g.congruenceAccel u α y = 0)
    {γ : ℝ → Fin 4 → ℝ}
    (hirrot : ∀ t : ℝ, 0 ≤ t → γ t ∈ g.domain →
      ∀ α β : Fin 4, g.congruenceVorticity u α β (γ t) = 0)
    {κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hE : ∀ t : ℝ, 0 ≤ t → γ t ∈ g.domain →
      ∀ μ ν : Fin 4, g.einstein μ ν (γ t) = κ ^ 2 * T μ ν (γ t))
    (hsec : ∀ t : ℝ, 0 ≤ t → γ t ∈ g.domain → g.SatisfiesSEC T (γ t))
    (hθ₀ : g.congruenceExpansion u (γ 0) < 0) :
    ¬ g.IsFutureCompleteCongruence u γ ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ t ∈ Set.Icc 0 T, γ t ∈ g.domain ∧ HasDerivAt γ (u (γ t)) t) →
        T < -3 / g.congruenceExpansion u (γ 0) := by
  refine ⟨fun hc => ?_, fun τ hτ hγ => ?_⟩
  · exact (g.timelike_congruence_breakdown_of_sec_4d e hg hu hu_unit hgeod
      (fun t ht => hirrot t ht (hc t ht).1) (fun t ht => hE t ht (hc t ht).1)
      (fun t ht => hsec t ht (hc t ht).1) hθ₀).1 hc
  · exact g.timelike_caustic_bound_of_sec_4d e hg hu hu_unit hgeod hτ hγ
      (fun t ht => hirrot t ht.1 (hγ t ht).1) (fun t ht => hE t ht.1 (hγ t ht).1)
      (fun t ht => hsec t ht.1 (hγ t ht).1) hθ₀

/-- **Domain-guarded null congruence breakdown for a trapped null pair (dimension `m + 1 ≥ 3`,
NEC, any `Λ`)**: as `null_pair_congruence_breakdown_of_nec`, but the field-equation and NEC
hypotheses are only required at parameters `t ≥ 0` with the curve inside `g.domain`. -/
theorem null_pair_congruence_breakdown_of_nec_onDomain {m : ℕ} (hm : 2 ≤ m)
    {g : MetricField (m + 1)} (e : OrthonormalCoframe m g (-1))
    (hg : g.IsSmooth 2)
    {S : Set (Fin (m + 1) → ℝ)} {kPlus kMinus : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    (htrapped : g.IsTrappedNullPair S kPlus kMinus)
    {γPlus γMinus : ℝ → Fin (m + 1) → ℝ}
    (hγPlus0 : γPlus 0 ∈ S) (hγMinus0 : γMinus 0 ∈ S)
    {Λ κ : ℝ} {T : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ}
    (hEPlus : ∀ t : ℝ, 0 ≤ t → γPlus t ∈ g.domain →
      ∀ μ ν : Fin (m + 1),
        g.einstein μ ν (γPlus t) + Λ * g.val (γPlus t) μ ν = κ ^ 2 * T μ ν (γPlus t))
    (hnecPlus : ∀ t : ℝ, 0 ≤ t → γPlus t ∈ g.domain → g.SatisfiesNEC T (γPlus t))
    (hEMinus : ∀ t : ℝ, 0 ≤ t → γMinus t ∈ g.domain →
      ∀ μ ν : Fin (m + 1),
        g.einstein μ ν (γMinus t) + Λ * g.val (γMinus t) μ ν = κ ^ 2 * T μ ν (γMinus t))
    (hnecMinus : ∀ t : ℝ, 0 ≤ t → γMinus t ∈ g.domain → g.SatisfiesNEC T (γMinus t)) :
    ¬ g.IsFutureCompleteCongruence kPlus γPlus ∧
    ¬ g.IsFutureCompleteCongruence kMinus γMinus ∧
    (∀ TPlus TMinus : ℝ, 0 ≤ TPlus → 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ g.domain ∧ HasDerivAt γPlus (kPlus (γPlus t)) t) →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ g.domain ∧ HasDerivAt γMinus (kMinus (γMinus t)) t) →
      TPlus < -((m : ℝ) - 1) / g.nullExpansion kPlus (γPlus 0) ∧
      TMinus < -((m : ℝ) - 1) / g.nullExpansion kMinus (γMinus 0)) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun TPlus TMinus hTp hTm hγp hγm => ⟨?_, ?_⟩⟩
  · -- Under completeness of `γPlus`, use `γPlus` for both curves of the original theorem.
    exact (g.null_pair_congruence_breakdown_of_nec (γPlus := γPlus) (γMinus := γPlus) hm e hg
      htrapped hγPlus0 hγPlus0
      (fun t ht => hEPlus t ht (hc t ht).1) (fun t ht => hnecPlus t ht (hc t ht).1)
      (fun t ht => hEPlus t ht (hc t ht).1) (fun t ht => hnecPlus t ht (hc t ht).1)).1 hc
  · -- Under completeness of `γMinus`, use `γMinus` for both curves of the original theorem.
    exact (g.null_pair_congruence_breakdown_of_nec (γPlus := γMinus) (γMinus := γMinus) hm e hg
      htrapped hγMinus0 hγMinus0
      (fun t ht => hEMinus t ht (hc t ht).1) (fun t ht => hnecMinus t ht (hc t ht).1)
      (fun t ht => hEMinus t ht (hc t ht).1) (fun t ht => hnecMinus t ht (hc t ht).1)).2.1 hc
  · exact g.null_caustic_bound_of_nec hm e hg htrapped.kPlus_cong.smooth
      htrapped.kPlus_cong.null htrapped.kPlus_cong.geodesic hTp hγp
      (fun t ht => htrapped.kPlus_cong.nonvanishing (γPlus t) (hγp t ht).1)
      (fun t ht => htrapped.kPlus_cong.twist_free (γPlus t) (hγp t ht).1)
      (fun t ht => hEPlus t ht.1 (hγp t ht).1) (fun t ht => hnecPlus t ht.1 (hγp t ht).1)
      (htrapped.thetaPlus_neg (γPlus 0) hγPlus0)
  · exact g.null_caustic_bound_of_nec hm e hg htrapped.kMinus_cong.smooth
      htrapped.kMinus_cong.null htrapped.kMinus_cong.geodesic hTm hγm
      (fun t ht => htrapped.kMinus_cong.nonvanishing (γMinus t) (hγm t ht).1)
      (fun t ht => htrapped.kMinus_cong.twist_free (γMinus t) (hγm t ht).1)
      (fun t ht => hEMinus t ht.1 (hγm t ht).1) (fun t ht => hnecMinus t ht.1 (hγm t ht).1)
      (htrapped.thetaMinus_neg (γMinus 0) hγMinus0)

/-- **Domain-guarded null congruence breakdown, 4D**: the case `m = 3` of
`null_pair_congruence_breakdown_of_nec_onDomain`, with bounds `T± < -2 / θ±(0)`. -/
theorem null_pair_congruence_breakdown_of_nec_4d_onDomain
    {g : MetricField 4} (e : OrthonormalCoframe 3 g (-1))
    (hg : g.IsSmooth 2)
    {S : Set (Fin 4 → ℝ)} {kPlus kMinus : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (htrapped : g.IsTrappedNullPair S kPlus kMinus)
    {γPlus γMinus : ℝ → Fin 4 → ℝ}
    (hγPlus0 : γPlus 0 ∈ S) (hγMinus0 : γMinus 0 ∈ S)
    {Λ κ : ℝ} {T : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hEPlus : ∀ t : ℝ, 0 ≤ t → γPlus t ∈ g.domain →
      ∀ μ ν : Fin 4,
        g.einstein μ ν (γPlus t) + Λ * g.val (γPlus t) μ ν = κ ^ 2 * T μ ν (γPlus t))
    (hnecPlus : ∀ t : ℝ, 0 ≤ t → γPlus t ∈ g.domain → g.SatisfiesNEC T (γPlus t))
    (hEMinus : ∀ t : ℝ, 0 ≤ t → γMinus t ∈ g.domain →
      ∀ μ ν : Fin 4,
        g.einstein μ ν (γMinus t) + Λ * g.val (γMinus t) μ ν = κ ^ 2 * T μ ν (γMinus t))
    (hnecMinus : ∀ t : ℝ, 0 ≤ t → γMinus t ∈ g.domain → g.SatisfiesNEC T (γMinus t)) :
    ¬ g.IsFutureCompleteCongruence kPlus γPlus ∧
    ¬ g.IsFutureCompleteCongruence kMinus γMinus ∧
    (∀ TPlus TMinus : ℝ, 0 ≤ TPlus → 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ g.domain ∧ HasDerivAt γPlus (kPlus (γPlus t)) t) →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ g.domain ∧ HasDerivAt γMinus (kMinus (γMinus t)) t) →
      TPlus < -2 / g.nullExpansion kPlus (γPlus 0) ∧
      TMinus < -2 / g.nullExpansion kMinus (γMinus 0)) := by
  have h := g.null_pair_congruence_breakdown_of_nec_onDomain (m := 3) (by decide) e hg htrapped
    hγPlus0 hγMinus0 hEPlus hnecPlus hEMinus hnecMinus
  refine ⟨h.1, h.2.1, fun TPlus TMinus hTp hTm hγp hγm => ?_⟩
  have hpair := h.2.2 TPlus TMinus hTp hTm hγp hγm
  norm_num at hpair
  exact hpair
end MetricField

/-! ### 2. FLRW: comoving congruence, diagonal coframe, perfect fluid -/

section FLRW

variable {a : ℝ → ℝ} {k : ℝ}

private theorem sigDiag_one : sigDiag 3 (-1) 1 = 1 := sigDiag_succ 3 (-1) 0
private theorem sigDiag_two : sigDiag 3 (-1) 2 = 1 := sigDiag_succ 3 (-1) 1
private theorem sigDiag_three : sigDiag 3 (-1) 3 = 1 := sigDiag_succ 3 (-1) 2

/-- Diagonal Lorentzian orthonormal coframe for FLRW:
`e = diag(1, a / √(1 - k r²), a r, a r sin θ)`. -/
noncomputable def flrwCoframe (a : ℝ → ℝ) (k : ℝ) (ha : ContDiff ℝ 2 a) :
    OrthonormalCoframe 3 (flrw a k ha) (-1) :=
  (flrwDiag a k ha).permCoframe (-1) (by norm_num) (fun _ => Equiv.refl _)
    (fun i x => ![1, a (x 0) / Real.sqrt (1 - k * x 1 ^ 2), a (x 0) * x 1,
      a (x 0) * x 1 * Real.sin (x 2)] i)
    (fun x hx i => by
      have hkr : 0 ≤ 1 - k * x 1 ^ 2 := le_of_lt hx.2.1
      fin_cases i <;>
        simp [sigDiag_one, sigDiag_two, sigDiag_three, div_pow, Real.sq_sqrt hkr] <;> ring)
    (fun x hx i => by
      rcases hx with ⟨ha0, hkr, hr, hsin⟩
      have hsq : Real.sqrt (1 - k * x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hkr).ne'
      fin_cases i <;> simp [ha0, hsq, hr.ne', hsin])

/-- The lowered comoving 1-form on FLRW is `u♭ = -dt`, i.e. `(u♭)_α = -δ_{α0}`. -/
private theorem flrw_lowerVec_comoving (ha : ContDiff ℝ 2 a) (x : Fin 4 → ℝ) (α : Fin 4) :
    (flrw a k ha).lowerVec flrwComoving α x = if α = 0 then -1 else 0 := by
  unfold MetricField.lowerVec
  rw [Fin.sum_univ_four]
  fin_cases α <;> simp [flrw, DiagonalMetric.toMetricField_val_apply, flrwComoving]

/-- The FLRW comoving congruence is irrotational (`ω_{αβ} = 0`) on `flrwDomain a k`. -/
theorem flrwComoving_vorticity_zero (ha : ContDiff ℝ 2 a) {x : Fin 4 → ℝ}
    (hx : x ∈ flrwDomain a k) (α β : Fin 4) :
    (flrw a k ha).congruenceVorticity flrwComoving α β x = 0 := by
  have hconst : ∀ γ : Fin 4, ∀ μ : Fin 4,
      partialDeriv μ ((flrw a k ha).lowerVec flrwComoving γ) x = 0 := by
    intro γ μ
    have hfun : (flrw a k ha).lowerVec flrwComoving γ = fun _ => if γ = 0 then -1 else 0 := by
      funext y; exact flrw_lowerVec_comoving ha y γ
    rw [hfun]
    exact partialDeriv_const μ _ x
  refine (flrw a k ha).congruenceVorticity_eq_zero_of_closed hx
    (MetricField.IsSmooth.of_le _ (flrw_isSmooth ha) (by norm_num))
    (fun α => (flrwComoving_smooth a k α).of_le (by norm_num))
    (fun α => flrwComoving_geodesic ha hx α) (fun α β => by rw [hconst, hconst]) α β

/-- Components of the comoving perfect fluid on FLRW: `T_{00} = ρ`, `T_{ii} = p g_{ii}`, and the
off-diagonal components vanish. -/
private theorem flrw_perfectFluid_comoving (ha : ContDiff ℝ 2 a) (ρ p : ℝ → ℝ)
    (x : Fin 4 → ℝ) :
    (flrw a k ha).perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0)) flrwComoving 0 0 x =
        ρ (x 0) ∧
      (∀ i : Fin 4, i ≠ 0 →
        (flrw a k ha).perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0)) flrwComoving
          i i x = p (x 0) * (flrw a k ha).val x i i) ∧
      (∀ μ ν : Fin 4, μ ≠ ν →
        (flrw a k ha).perfectFluidStress (fun y => ρ (y 0)) (fun y => p (y 0)) flrwComoving
          μ ν x = 0) := by
  refine ⟨?_, fun i hi => ?_, fun μ ν hμν => ?_⟩
  · simp only [MetricField.perfectFluidStress, flrw_lowerVec_comoving, ite_true]
    simp [flrw]
  · simp only [MetricField.perfectFluidStress, flrw_lowerVec_comoving, hi, ite_false]
    ring
  · simp only [MetricField.perfectFluidStress, flrw_lowerVec_comoving]
    rw [show (flrw a k ha).val x μ ν = 0 by
      simp [flrw, DiagonalMetric.toMetricField_val_apply, hμν]]
    by_cases h0 : μ = 0
    · have : ν ≠ 0 := fun h => hμν (h0.trans h.symm)
      simp [h0, this]
    · simp [h0]

/-- **Timelike congruence breakdown on FLRW with an SEC perfect fluid.**
Let `a` be a `C^2` scale factor and `ρ, p` functions of time such that, at every time with
`a t ≠ 0`, the Friedmann equations with `Λ = 0` hold for the comoving perfect fluid and
`ρ + p ≥ 0`, `ρ + 3 p ≥ 0`. Then every hypothesis of the (domain-guarded) timelike breakdown
theorem holds for the comoving congruence `u = ∂_t` with the coframe `flrwCoframe`; hence for any
curve `γ` starting in the chart at a contracting time (`a'/a < 0` at `γ 0`), `γ` is not a
future-complete integral curve of `u` in the chart, and any integral curve on `[0, T]` satisfies
`T < -a(t₀) / a'(t₀)` (the Hubble time at `t₀ = γ 0 0`, which equals `-3 / θ(γ 0)`). -/
theorem flrw_timelike_congruence_breakdown {a : ℝ → ℝ} {k κ : ℝ} (ha : ContDiff ℝ 2 a)
    {ρ p : ℝ → ℝ}
    (hF1 : ∀ t : ℝ, a t ≠ 0 → 3 * (deriv a t ^ 2 + k) / a t ^ 2 = κ ^ 2 * ρ t)
    (hF2 : ∀ t : ℝ, a t ≠ 0 →
      -(2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2) = κ ^ 2 * p t)
    (hnec : ∀ t : ℝ, a t ≠ 0 → 0 ≤ ρ t + p t)
    (hsec : ∀ t : ℝ, a t ≠ 0 → 0 ≤ ρ t + 3 * p t)
    {γ : ℝ → Fin 4 → ℝ} (hγ0 : γ 0 ∈ flrwDomain a k)
    (hcontract : deriv a (γ 0 0) / a (γ 0 0) < 0) :
    ¬ (flrw a k ha).IsFutureCompleteCongruence flrwComoving γ ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ t ∈ Set.Icc 0 T, γ t ∈ flrwDomain a k ∧ HasDerivAt γ (flrwComoving (γ t)) t) →
        T < -a (γ 0 0) / deriv a (γ 0 0) := by
  set g := flrw a k ha
  have hθ : g.congruenceExpansion flrwComoving (γ 0) = 3 * deriv a (γ 0 0) / a (γ 0 0) :=
    flrwComoving_expansion ha hγ0
  have ha0 : a (γ 0 0) ≠ 0 := hγ0.1
  have hθneg : g.congruenceExpansion flrwComoving (γ 0) < 0 := by
    rw [hθ, mul_div_assoc]; linarith
  have hEq : ∀ y ∈ g.domain, ∀ μ ν : Fin 4, g.einstein μ ν y =
      κ ^ 2 * g.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0)) flrwComoving μ ν y := by
    intro y hy
    obtain ⟨h00, hii, hoff⟩ := flrw_perfectFluid_comoving (k := k) ha ρ p y
    have h := (flrw_friedmann_kappa_iff ha hy (ρ (y 0)) (p (y 0)) 0 κ
      (fun μ ν => g.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0)) flrwComoving μ ν y)
      h00 hii hoff).mpr ⟨by rw [sub_zero]; exact hF1 _ hy.1, by rw [add_zero]; exact hF2 _ hy.1⟩
    intro μ ν
    simpa using h μ ν
  have hSEC : ∀ y ∈ g.domain,
      g.SatisfiesSEC (g.perfectFluidStress (fun z => ρ (z 0)) (fun z => p (z 0)) flrwComoving) y :=
    fun y hy => g.perfectFluid_sec_4d hy (flrwComoving_unitTimelike ha)
      ((flrwCoframe a k ha).reverseCauchySchwarz hy) ⟨hnec _ hy.1, hsec _ hy.1⟩
  have h := g.timelike_congruence_breakdown_of_sec_4d_onDomain (flrwCoframe a k ha) (flrw_isSmooth ha)
    (flrwComoving_smooth a k) (fun y _ => flrwComoving_unitTimelike ha)
    (fun y hy α => flrwComoving_geodesic ha hy α)
    (fun t _ hy α β => flrwComoving_vorticity_zero ha hy α β)
    (fun t _ hy => hEq _ hy) (fun t _ hy => hSEC _ hy) hθneg
  have hd : deriv a (γ 0 0) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hcontract; exact lt_irrefl _ hcontract
  have hconv : -3 / g.congruenceExpansion flrwComoving (γ 0) = -a (γ 0 0) / deriv a (γ 0 0) := by
    rw [hθ]; field_simp
  refine ⟨h.1, fun T hT hγ => ?_⟩
  rw [← hconv]
  exact h.2 T hT hγ

end FLRW

/-! ### 3. A concrete contracting solution: coasting FLRW `a(t) = -t`, `k = 0` -/

section Coasting

/-- Scale factor of the contracting coasting FLRW solution, `a(t) = -t` (contracting for
`t < 0`, crunch at `t = 0`). -/
def coastingScale : ℝ → ℝ := fun t => -t

theorem coastingScale_contDiff : ContDiff ℝ 2 coastingScale := contDiff_id.neg

private theorem deriv_coastingScale : deriv coastingScale = fun _ => -1 := by
  funext t
  show deriv (fun t : ℝ => -t) t = -1
  exact (hasDerivAt_id t).neg.deriv

/-- Energy density of the coasting solution, `ρ(t) = 3 / (κ² t²)`. -/
noncomputable def coastingDensity (κ : ℝ) : ℝ → ℝ := fun t => 3 / (κ ^ 2 * t ^ 2)

/-- Pressure of the coasting solution, `p(t) = -1 / (κ² t²) = -ρ / 3`. -/
noncomputable def coastingPressure (κ : ℝ) : ℝ → ℝ := fun t => -1 / (κ ^ 2 * t ^ 2)

/-- **Concrete instance (coasting FLRW).** For `a(t) = -t`, `k = 0`, and the perfect fluid
`ρ = 3 / (κ² t²)`, `p = -ρ / 3` (`κ ≠ 0`), the Friedmann equations and the SEC
(`ρ + p > 0`, `ρ + 3 p = 0`) hold wherever `a ≠ 0`, so `flrw_timelike_congruence_breakdown`
applies: for any curve starting in the chart at a time `t₀ < 0`, it is not a future-complete
integral curve of `∂_t`, and every integral curve on `[0, T]` has `T < -t₀`. -/
theorem coastingFLRW_timelike_congruence_breakdown {κ : ℝ} (hκ : κ ≠ 0)
    {γ : ℝ → Fin 4 → ℝ} (hγ0 : γ 0 ∈ flrwDomain coastingScale 0) (ht₀ : γ 0 0 < 0) :
    ¬ (flrw coastingScale 0 coastingScale_contDiff).IsFutureCompleteCongruence flrwComoving γ ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ t ∈ Set.Icc 0 T,
          γ t ∈ flrwDomain coastingScale 0 ∧ HasDerivAt γ (flrwComoving (γ t)) t) →
        T < -γ 0 0 := by
  have h := flrw_timelike_congruence_breakdown (k := 0) (κ := κ) coastingScale_contDiff
    (ρ := coastingDensity κ) (p := coastingPressure κ)
    (fun t ht => by
      simp only [deriv_coastingScale, coastingScale, coastingDensity] at ht ⊢
      have ht' : t ≠ 0 := neg_ne_zero.mp ht
      field_simp; ring)
    (fun t ht => by
      simp only [deriv_coastingScale, deriv_const, coastingScale,
        coastingPressure] at ht ⊢
      have ht' : t ≠ 0 := neg_ne_zero.mp ht
      field_simp; ring)
    (fun t ht => by
      simp only [coastingScale, coastingDensity, coastingPressure] at ht ⊢
      have ht' : t ≠ 0 := neg_ne_zero.mp ht
      rw [← add_div]; exact div_nonneg (by norm_num) (by positivity))
    (fun t ht => by
      simp only [coastingDensity, coastingPressure]
      rw [mul_div_assoc', ← add_div]; norm_num)
    hγ0
    (by
      simp only [deriv_coastingScale, coastingScale]
      rw [neg_div_neg_eq]; exact one_div_neg.mpr ht₀)
  refine ⟨h.1, fun T hT hγ => ?_⟩
  have := h.2 T hT hγ
  simpa [deriv_coastingScale, coastingScale, div_neg] using this

/-- The comoving worldline `t ↦ (t₀ + t, r₀, θ₀, φ₀)` from a point `x₀` of the coasting chart
with `t₀ = x₀ 0 < 0` is an integral curve of `∂_t` inside the chart on `[0, T]` for every
`T < -t₀`. Hence the strict bound `T < -t₀` of `coastingFLRW_timelike_congruence_breakdown` is
sharp in the limit: the hypotheses of the interval statement are satisfied for every
`T ∈ [0, -t₀)`, and `-t₀` is exactly the time at which the worldline reaches `a = 0` and leaves
the chart. -/
theorem coastingFLRW_comoving_worldline {x₀ : Fin 4 → ℝ}
    (hx₀ : x₀ ∈ flrwDomain coastingScale 0) {T : ℝ} (hT : T < -x₀ 0) :
    ∀ t ∈ Set.Icc 0 T,
      (fun s => Function.update x₀ 0 (x₀ 0 + s)) t ∈ flrwDomain coastingScale 0 ∧
      HasDerivAt (fun s => Function.update x₀ 0 (x₀ 0 + s))
        (flrwComoving ((fun s => Function.update x₀ 0 (x₀ 0 + s)) t)) t := by
  intro t ht
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [coastingScale, Function.update_self]
    have : x₀ 0 + t < 0 := by linarith [ht.2]
    exact neg_ne_zero.mpr this.ne
  · simp
  · simpa using hx₀.2.2.1
  · simpa using hx₀.2.2.2
  · have hfun : (fun s => Function.update x₀ 0 (x₀ 0 + s)) =
        fun s => x₀ + s • (![1, 0, 0, 0] : Fin 4 → ℝ) := by
      funext s μ
      fin_cases μ <;> simp
    rw [hfun]
    have := ((hasDerivAt_id t).smul_const (![1, 0, 0, 0] : Fin 4 → ℝ)).const_add x₀
    simpa [flrwComoving] using this

end Coasting

/-! ### 4. Schwarzschild: coframe adapted to the interior and the radial trapped null pair -/

section Schwarzschild

/-- The Schwarzschild redshift function `F(r) = 1 - 2M/r`, as a named function so that the
coframe computations below treat `F(r)` as an atom. -/
noncomputable def schwarzF (M r : ℝ) : ℝ := 1 - 2 * M / r

private theorem schwarzschildDiag_diag_apply (M : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :
    (schwarzschildDiag M).diag i x =
      ![-schwarzF M (x 1), (schwarzF M (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] i := by
  fin_cases i <;> rfl

/-- Pointwise index permutation for the Schwarzschild coframe: the identity outside the horizon,
and the swap `0 ↔ 1` inside (where `r` is the timelike coordinate). -/
noncomputable def schwarzschildFramePerm (M : ℝ) (x : Fin 4 → ℝ) : Equiv.Perm (Fin 4) :=
  if 0 < schwarzF M (x 1) then Equiv.refl _ else Equiv.swap 0 1

/-- Frame coefficients of the Schwarzschild coframe, with `F = 1 - 2M/r`. Outside the horizon
(`F > 0`): `e⁰ = √F dt`, `e¹ = (√F)⁻¹ dr`. Inside (`F < 0`): `e⁰ = (√(-F))⁻¹ dr` (the timelike
leg is along `dr`), `e¹ = √(-F) dt`. In both regions `e² = r dθ`, `e³ = r sin θ dφ`. -/
noncomputable def schwarzschildFrameCoeff (M : ℝ) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if 0 < schwarzF M (x 1) then
    ![Real.sqrt (schwarzF M (x 1)), (Real.sqrt (schwarzF M (x 1)))⁻¹, x 1,
      x 1 * Real.sin (x 2)] i
  else
    ![(Real.sqrt (-schwarzF M (x 1)))⁻¹, Real.sqrt (-schwarzF M (x 1)), x 1,
      x 1 * Real.sin (x 2)] i

/-- Orthonormal Lorentzian coframe for Schwarzschild on the whole chart `schwarzschildDomain M`,
adapted to the interior (`e⁰ ∝ dr` where `r < 2M`). Its coefficients are given by one formula on
the exterior part `r > 2M` of the chart and by another on the interior part `0 < r < 2M` (the
horizon `r = 2M` is not in the chart). Each part is open but not connected, since the chart also
excludes the loci `sin θ = 0` (infinitely many components in `θ`). On each part the coefficients
are smooth in `x` (an informal remark: `OrthonormalCoframe` requires no regularity in `x`). -/
noncomputable def schwarzschildCoframe (M : ℝ) : OrthonormalCoframe 3 (schwarzschild M) (-1) :=
  (schwarzschildDiag M).permCoframe (-1) (by norm_num) (schwarzschildFramePerm M)
    (schwarzschildFrameCoeff M)
    (fun x hx i => by
      have hf : schwarzF M (x 1) ≠ 0 := hx.2.1
      rw [schwarzschildDiag_diag_apply]
      unfold schwarzschildFrameCoeff schwarzschildFramePerm
      by_cases hpos : 0 < schwarzF M (x 1)
      · have h1 : 0 ≤ schwarzF M (x 1) := hpos.le
        fin_cases i <;>
          simp [hpos, sigDiag_one, sigDiag_two, sigDiag_three, inv_pow, Real.sq_sqrt h1]
        ring
      · have hneg : schwarzF M (x 1) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hf
        have h1 : 0 ≤ -schwarzF M (x 1) := by linarith
        fin_cases i <;>
          simp [hpos, sigDiag_one, sigDiag_two, sigDiag_three, inv_pow, Real.sq_sqrt h1,
            Equiv.swap_apply_of_ne_of_ne]
        ring)
    (fun x hx i => by
      have hf : schwarzF M (x 1) ≠ 0 := hx.2.1
      have hr : x 1 ≠ 0 := hx.1.ne'
      have hsin : Real.sin (x 2) ≠ 0 := hx.2.2
      unfold schwarzschildFrameCoeff
      by_cases hpos : 0 < schwarzF M (x 1)
      · have h1 : Real.sqrt (schwarzF M (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        fin_cases i <;> simp [hpos, h1, hr, hsin]
      · have hneg : schwarzF M (x 1) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hf
        have h1 : Real.sqrt (-schwarzF M (x 1)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        fin_cases i <;> simp [hpos, h1, hr, hsin])

/-- At every interior point (`0 < r < 2M`), the timelike leg of `schwarzschildCoframe` is
`e⁰ = (√(2M/r - 1))⁻¹ dr`: its only nonzero component is the `dr` one. -/
theorem schwarzschildCoframe_interior_e0 {M : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildInterior M) (μ : Fin 4) :
    (schwarzschildCoframe M).coframe x 0 μ =
      if μ = 1 then (Real.sqrt (2 * M / x 1 - 1))⁻¹ else 0 := by
  have hneg : ¬ 0 < schwarzF M (x 1) := by
    have hgt : 1 < 2 * M / x 1 := (one_lt_div hx.1).mpr hx.2.1
    unfold schwarzF; linarith
  have hF : -schwarzF M (x 1) = 2 * M / x 1 - 1 := by unfold schwarzF; ring
  change ((Matrix.diagonal fun a => schwarzschildFrameCoeff M a x).submatrix id
      (schwarzschildFramePerm M x).symm) 0 μ = _
  simp only [Matrix.submatrix_apply, id, Matrix.diagonal_apply, schwarzschildFramePerm,
    schwarzschildFrameCoeff, hneg, ite_false, hF]
  fin_cases μ <;> simp [Equiv.swap_apply_of_ne_of_ne]
/-- **Null congruence breakdown on Schwarzschild (vacuum, `Λ = 0`).**
With `T = 0`, `Λ = 0`, `κ = 1`, the coframe `schwarzschildCoframe M`, and the radial trapped null
pair `schwarzschildNullPlus M`, `schwarzschildNullMinus M` on the interior region, every
hypothesis of the domain-guarded null breakdown theorem holds. Consequently, for integral curves
starting inside the horizon, neither radial null field is future-complete in the chart, and any
integral curves on `[0, T₊]`, `[0, T₋]` satisfy `T₊ < r(γ₊ 0)`, `T₋ < r(γ₋ 0)`
(`-2 / θ = r` since `θ = -2 / r`).

The statement holds for every `M`, but for `M ≤ 0` the interior `0 < r < 2M` is empty and the
theorem is vacuous; the meaningful case is `0 < M`. For that case
`schwarzschild_interior_null_pair_nonvacuous` exhibits, from any interior point, explicit radial
null integral curves satisfying the interval hypotheses for every `T < r(γ± 0)`, so the bound is
strict and sharp in the limit. As noted in the module docstring, `r(γ± 0)` is exactly the affine
time for these curves to reach `r = 0`, where they leave the chart. -/
theorem schwarzschild_interior_null_pair_breakdown (M : ℝ) {γPlus γMinus : ℝ → Fin 4 → ℝ}
    (hγPlus0 : γPlus 0 ∈ schwarzschildInterior M)
    (hγMinus0 : γMinus 0 ∈ schwarzschildInterior M) :
    ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullPlus M) γPlus ∧
    ¬ (schwarzschild M).IsFutureCompleteCongruence (schwarzschildNullMinus M) γMinus ∧
    (∀ TPlus TMinus : ℝ, 0 ≤ TPlus → 0 ≤ TMinus →
      (∀ t ∈ Set.Icc 0 TPlus, γPlus t ∈ schwarzschildDomain M ∧
        HasDerivAt γPlus (schwarzschildNullPlus M (γPlus t)) t) →
      (∀ t ∈ Set.Icc 0 TMinus, γMinus t ∈ schwarzschildDomain M ∧
        HasDerivAt γMinus (schwarzschildNullMinus M (γMinus t)) t) →
      TPlus < γPlus 0 1 ∧ TMinus < γMinus 0 1) := by
  have hE : ∀ y ∈ (schwarzschild M).domain, ∀ μ ν : Fin 4,
      (schwarzschild M).einstein μ ν y + 0 * (schwarzschild M).val y μ ν =
        (1 : ℝ) ^ 2 * (fun _ _ _ => (0 : ℝ)) μ ν y := by
    intro y hy μ ν
    rw [schwarzschild_einstein_zero hy μ ν]; ring
  have hnec : ∀ y : Fin 4 → ℝ,
      (schwarzschild M).SatisfiesNEC (fun _ _ _ => (0 : ℝ)) y := by
    intro y k _
    simp [MetricField.contract02]
  have h := (schwarzschild M).null_pair_congruence_breakdown_of_nec_4d_onDomain
    (schwarzschildCoframe M) (schwarzschild_isSmooth M 2)
    (schwarzschild_interior_trapped_null_pair M).1 hγPlus0 hγMinus0
    (fun t _ hy => hE _ hy) (fun t _ _ => hnec _)
    (fun t _ hy => hE _ hy) (fun t _ _ => hnec _)
  have hθP := schwarzschildNullPlus_expansion M (mem_schwarzschildDomain_of_interior hγPlus0)
  have hθM := schwarzschildNullMinus_expansion M (mem_schwarzschildDomain_of_interior hγMinus0)
  have hrP : γPlus 0 1 ≠ 0 := hγPlus0.1.ne'
  have hrM : γMinus 0 1 ≠ 0 := hγMinus0.1.ne'
  refine ⟨h.1, h.2.1, fun TPlus TMinus hTp hTm hγp hγm => ?_⟩
  have hb := h.2.2 TPlus TMinus hTp hTm hγp hγm
  rw [hθP, hθM] at hb
  have e1 : -2 / (-2 / γPlus 0 1) = γPlus 0 1 := by field_simp
  have e2 : -2 / (-2 / γMinus 0 1) = γMinus 0 1 := by field_simp
  rw [e1, e2] at hb
  exact hb

/-- Explicit radial integral curve of `schwarzschildNull M s` (`s = -1`: `k₊`, `s = 1`: `k₋`)
from a point `x₀` inside the horizon, with affine parameter `λ`:
`r(λ) = r₀ - λ`, `t(λ) = t₀ + s (λ - 2M log((2M - r₀ + λ) / (2M - r₀)))`, `θ, φ` constant.
Indeed `dt/dλ = s (1 - 2M / (2M - r₀ + λ)) = s r / (r - 2M) = s (1 - 2M/r)⁻¹`. -/
noncomputable def schwarzschildRadialNullCurve (M s : ℝ) (x₀ : Fin 4 → ℝ) (l : ℝ) :
    Fin 4 → ℝ :=
  ![x₀ 0 + s * (l - 2 * M * Real.log ((2 * M - x₀ 1 + l) / (2 * M - x₀ 1))), x₀ 1 - l, x₀ 2,
    x₀ 3]

/-- The radial null curve starts at `x₀` (when `r₀ ≠ 2M`). -/
theorem schwarzschildRadialNullCurve_zero (M s : ℝ) (x₀ : Fin 4 → ℝ) (hc : 2 * M - x₀ 1 ≠ 0) :
    schwarzschildRadialNullCurve M s x₀ 0 = x₀ := by
  ext i
  fin_cases i <;> simp [schwarzschildRadialNullCurve, div_self hc]

/-- From a point `x₀` of `schwarzschildInterior M` with `r₀ = x₀ 1`, the curve
`schwarzschildRadialNullCurve M s x₀` stays in the interior and is an integral curve of
`schwarzschildNull M s` at every `λ ∈ [0, T]`, for every `T < r₀`. -/
theorem schwarzschildRadialNullCurve_integral {M s : ℝ} {x₀ : Fin 4 → ℝ}
    (hx₀ : x₀ ∈ schwarzschildInterior M) {T : ℝ} (hT : T < x₀ 1) :
    ∀ l ∈ Set.Icc 0 T,
      schwarzschildRadialNullCurve M s x₀ l ∈ schwarzschildInterior M ∧
      HasDerivAt (schwarzschildRadialNullCurve M s x₀)
        (schwarzschildNull M s (schwarzschildRadialNullCurve M s x₀ l)) l := by
  intro l hl
  obtain ⟨hr₀, hr₀M, hsin⟩ := hx₀
  have hr : 0 < x₀ 1 - l := by linarith [hl.2]
  have hrM : x₀ 1 - l < 2 * M := by linarith [hl.1]
  have hc : 0 < 2 * M - x₀ 1 := by linarith
  have hu : 0 < 2 * M - x₀ 1 + l := by linarith [hl.1]
  refine ⟨⟨by simpa [schwarzschildRadialNullCurve] using hr,
    by simpa [schwarzschildRadialNullCurve] using hrM,
    by simpa [schwarzschildRadialNullCurve] using hsin⟩, ?_⟩
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · -- `t` component
    have hf : HasDerivAt (fun l => (2 * M - x₀ 1 + l) / (2 * M - x₀ 1))
        (1 / (2 * M - x₀ 1)) l :=
      ((hasDerivAt_id l).const_add (2 * M - x₀ 1)).div_const _
    have hlog := hf.log (div_pos hu hc).ne'
    have h := (((hasDerivAt_id l).sub (hlog.const_mul (2 * M))).const_mul s).const_add (x₀ 0)
    refine h.congr_deriv ?_
    simp only [schwarzschildNull, schwarzschildRadialNullCurve, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.isValue]
    have hr' : x₀ 1 - l ≠ 0 := hr.ne'
    have hd : x₀ 1 - l - 2 * M ≠ 0 := by linarith
    rw [show 1 - 2 * M / (x₀ 1 - l) = (x₀ 1 - l - 2 * M) / (x₀ 1 - l) by field_simp, inv_div]
    field_simp
    ring
  · -- `r` component
    simpa [schwarzschildNull, schwarzschildRadialNullCurve] using
      (hasDerivAt_id l).const_sub (x₀ 1)
  · simpa [schwarzschildNull, schwarzschildRadialNullCurve] using hasDerivAt_const l (x₀ 2)
  · simpa [schwarzschildNull, schwarzschildRadialNullCurve] using hasDerivAt_const l (x₀ 3)

/-- **Non-vacuity of `schwarzschild_interior_null_pair_breakdown`.** If `x₀` lies inside the
horizon (which forces `0 < M`), then the explicit radial curves `γ₊ = schwarzschildRadialNullCurve
M (-1) x₀` and `γ₋ = schwarzschildRadialNullCurve M 1 x₀` start at `x₀ ∈ schwarzschildInterior M`
and, for every `T < r₀ = x₀ 1`, satisfy the interval hypotheses of that theorem on `[0, T]`: they
stay in `schwarzschildDomain M` and are integral curves of `k₊` resp. `k₋`. Hence all hypotheses
of the theorem, including those of its interval clause with `T₊ = T₋ = T` for any `T ∈ [0, r₀)`,
are satisfied, and its bound `T < r₀` is sharp in the limit `T → r₀`. -/
theorem schwarzschild_interior_null_pair_nonvacuous {M : ℝ} {x₀ : Fin 4 → ℝ}
    (hx₀ : x₀ ∈ schwarzschildInterior M) {T : ℝ} (hT : T < x₀ 1) :
    0 < M ∧
    schwarzschildRadialNullCurve M (-1) x₀ 0 = x₀ ∧
    schwarzschildRadialNullCurve M 1 x₀ 0 = x₀ ∧
    (∀ t ∈ Set.Icc 0 T, schwarzschildRadialNullCurve M (-1) x₀ t ∈ schwarzschildDomain M ∧
      HasDerivAt (schwarzschildRadialNullCurve M (-1) x₀)
        (schwarzschildNullPlus M (schwarzschildRadialNullCurve M (-1) x₀ t)) t) ∧
    (∀ t ∈ Set.Icc 0 T, schwarzschildRadialNullCurve M 1 x₀ t ∈ schwarzschildDomain M ∧
      HasDerivAt (schwarzschildRadialNullCurve M 1 x₀)
        (schwarzschildNullMinus M (schwarzschildRadialNullCurve M 1 x₀ t)) t) := by
  have hc : 2 * M - x₀ 1 ≠ 0 := by linarith [hx₀.2.1]
  have hP : schwarzschildNullPlus M = schwarzschildNull M (-1) := by
    ext x μ; fin_cases μ <;> simp [schwarzschildNullPlus, schwarzschildNull]
  have hM : schwarzschildNullMinus M = schwarzschildNull M 1 := by
    ext x μ; fin_cases μ <;> simp [schwarzschildNullMinus, schwarzschildNull]
  refine ⟨by linarith [hx₀.1, hx₀.2.1], schwarzschildRadialNullCurve_zero M _ x₀ hc,
    schwarzschildRadialNullCurve_zero M _ x₀ hc, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨hmem, hd⟩ := schwarzschildRadialNullCurve_integral (s := -1) hx₀ hT t ht
    exact ⟨mem_schwarzschildDomain_of_interior hmem, hP ▸ hd⟩
  · obtain ⟨hmem, hd⟩ := schwarzschildRadialNullCurve_integral (s := 1) hx₀ hT t ht
    exact ⟨mem_schwarzschildDomain_of_interior hmem, hM ▸ hd⟩

end Schwarzschild

end PseudoRiemannian
