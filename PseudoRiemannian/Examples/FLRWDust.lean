import PseudoRiemannian.Examples.FLRWRicci

/-! # The trace-reversed dust equation for contracting flat FLRW

In units `8πG = 1` with zero cosmological constant, the dust density is
`4 / (3 t²)` and the comoving four-velocity is `W0.field`. We verify the
quadratic form of the equation on every tangent vector.
-/

namespace PseudoRiemannian.Penrose.FLRWWitness

open scoped Manifold

local notation "IV" => 𝓘(ℝ, Fin 4 → ℝ)

private theorem dust_derivatives {t : ℝ} (ht : t < 0) :
    sad t = 2 * sa t / (3 * t) ∧ sadd t = -2 * sa t / (9 * t ^ 2) := by
  have hn : -t ≠ 0 := neg_ne_zero.mpr ht.ne
  unfold sad sadd sa
  rw [show -(4 : ℝ) / 3 = -(1 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub_one hn,
      show -(1 : ℝ) / 3 = (2 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub_one hn]
  constructor <;> field_simp [ht.ne]

theorem flrw_comoving_inner (p : FM) (v : TangentSpace IV p) :
    flrw.form p v (W0.field p) = -(v 0) := by
  change fG p.1 v e0 = _
  rw [fG_apply p.1 v e0]
  simp [e0]

theorem flrw_comoving_unit (p : FM) :
    flrw.form p (W0.field p) (W0.field p) = -1 := by
  rw [flrw_comoving_inner]
  change -(e0 0) = -1
  simp [e0]

theorem flrw_dust_density_pos (p : FM) : 0 < 4 / (3 * (p.1 0) ^ 2) := by
  have ht : p.1 0 ≠ 0 := (mem_dom p : p.1 0 < 0).ne
  positivity

/-- The trace-reversed Einstein equation for dust, evaluated on any tangent vector. -/
theorem flrw_ricci_dust (p : FM) (v : TangentSpace IV p) :
    flrw.ricciAt p v = 4 / (3 * (p.1 0) ^ 2) *
      (flrw.form p v (W0.field p) ^ 2 + flrw.form p v v / 2) := by
  have ht : p.1 0 < 0 := mem_dom p
  obtain ⟨hd, hdd⟩ := dust_derivatives ht
  have ha := (sa_pos ht).ne'
  rw [ricciAt_eq, hd, hdd, flrw_comoving_inner, flrw_form, fG_apply p.1 v v]
  field_simp [ht.ne, ha]
  ring

/-- Exact null Ricci contraction in cosmic time. -/
theorem flrw_ricci_null_explicit (p : FM) (v : TangentSpace IV p)
    (hv : flrw.form p v v = 0) :
    flrw.ricciAt p v = 4 / (3 * (p.1 0) ^ 2) * v 0 ^ 2 := by
  rw [flrw_ricci_dust, flrw_comoving_inner, hv]
  ring

end PseudoRiemannian.Penrose.FLRWWitness
