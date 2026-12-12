import PseudoRiemannian.Matter.EnergyConditions.PenroseCausalCurveFinite

/-!
# Compactness of diamonds by local compactness and global confinement

Only the local graph near the diagonal has to be compact in patches.
No geodesic replacement or limit-curve theorem is required for the
larger relation enclosing each diamond.
-/

namespace PseudoRiemannian.Penrose.SplitAtlas

open Set

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (A : SplitAtlas X ι)

/-- Every event is interior to a patch on which the restricted causal graph
is compact. This refers to the spacetime relation, even if the connecting
chain goes out of the patch. -/
def LocalCompactGraphs : Prop :=
  ∀ x, ∃ P, x ∈ interior P ∧ CompactGraphOn A.Reaches P

private theorem leg_path {x y : ℝ × X} (h : A.CausalLeg x y) :
    ∃ (γ : ℝ → ℝ × X) (a b : ℝ), a ≤ b ∧ γ a = x ∧ γ b = y ∧
      ContinuousOn γ (Icc a b) ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, A.Reaches (γ u) (γ v) := by
  rcases h with ⟨γ,a,b,hab,rfl,rfl,h⟩|⟨γ,a,b,hab,rfl,rfl,h⟩
  · refine ⟨γ,a,b,hab.le,rfl,rfl,fun u hu => (h u hu).1.continuousWithinAt,?_⟩
    intro u hu v hv
    rcases hv.1.eq_or_lt with rfl|huv
    · exact .refl
    exact Relation.ReflTransGen.single (.inl ⟨γ,u,v,huv,rfl,rfl,
      fun t ht => h t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩⟩)
  · exact ⟨γ,a,b,hab.le,rfl,rfl,fun u hu => (h u hu).1.continuousWithinAt,
      fun _ hu _ hv => h.reaches hu.1 hv.1 hv.2⟩

private theorem chain_propagation {κ : Type*} {P : κ → Set (ℝ × X)} {p q : ℝ × X}
    (hc : ∀ z, A.Reaches p z → A.Reaches z q → ∃ i, z ∈ interior (P i))
    {D : Set (ℝ × X)} (hD : ∀ i, ∀ x ∈ D, x ∈ P i → ∀ y ∈ P i, A.Reaches x y → y ∈ D)
    {x y : ℝ × X} (hx : A.Reaches p x) (h : A.Reaches x y)
    (hy : A.Reaches y q) (hxD : x ∈ D) : y ∈ D := by
  induction h with
  | refl => exact hxD
  | @tail z w hz hw ih =>
    have hzD := ih (Relation.ReflTransGen.head hw hy)
    obtain ⟨γ,a,b,hab,ha,hb,hcγ,hγ⟩ := A.leg_path hw
    rw [← hb]
    apply along_open_cover (U := fun i => interior (P i)) (fun _ => isOpen_interior)
      hab hcγ _ (ha.symm ▸ hzD : γ a ∈ D)
    · intro i u hu v hv hmap huD
      exact hD i _ huD (interior_subset (hmap (left_mem_Icc.mpr hv.1))) _
        (interior_subset (hmap (right_mem_Icc.mpr hv.1))) (hγ u hu v hv)
    · intro t ht
      have hzt := hγ a (left_mem_Icc.mpr hab) t ht
      have htw := hγ t ht b (right_mem_Icc.mpr ht.2)
      rw [ha] at hzt
      rw [hb] at htw
      exact hc _ ((hx.trans hz).trans hzt) (htw.trans hy)

variable [T2Space X]

/-- A compact enclosure suffices for one specified diamond. -/
theorem compact_diamond_of_enclosure (hl : A.LocalCompactGraphs)
    (p q : ℝ × X) {K : Set (ℝ × X)} (hK : IsCompact K)
    (hsub : {z | A.Reaches p z ∧ A.Reaches z q} ⊆ K) :
    IsCompact {z | A.Reaches p z ∧ A.Reaches z q} := by
  choose P hi hp using hl
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x => interior (P x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,hi x⟩)
  have hc (z) (hz : A.Reaches p z) (hz' : A.Reaches z q) :
      ∃ i : s, z ∈ interior (P i.val) := by
    obtain ⟨i,hsi,hzi⟩ := mem_iUnion₂.mp (hs (hsub (show z ∈ _ from ⟨hz,hz'⟩)))
    exact ⟨⟨i,hsi⟩,hzi⟩
  obtain ⟨F,hF,hpF,hFp,hFs⟩ := compact_saturation A.Reaches P
    (fun _ => .refl) (fun h k => h.trans k) hp s (isCompact_singleton (x := p))
  let B := fun x y => A.Reaches y x
  have hb (i) : CompactGraphOn B (P i) := by
    have he : {z : (ℝ × X) × (ℝ × X) | z.1 ∈ P i ∧ z.2 ∈ P i ∧ B z.1 z.2} =
        Prod.swap '' {z : (ℝ × X) × (ℝ × X) | z.1 ∈ P i ∧ z.2 ∈ P i ∧ A.Reaches z.1 z.2} := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hx,hy,h⟩
        exact ⟨(y,x),⟨hy,hx,h⟩,rfl⟩
      · rintro ⟨⟨u,v⟩,⟨hu,hv,h⟩,he⟩
        change (v,u) = (x,y) at he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨hv,hu,h⟩
    unfold CompactGraphOn
    rw [he]
    exact IsCompact.image (hp i) continuous_swap
  obtain ⟨G,hG,hqG,hGq,hGs⟩ := compact_saturation B P
    (fun _ => .refl) (fun h k => Relation.ReflTransGen.trans k h) hb s
    (isCompact_singleton (x := q))
  have he : {z | A.Reaches p z ∧ A.Reaches z q} = F ∩ G := by
    ext z
    constructor
    · rintro ⟨hpz,hzq⟩
      refine ⟨A.chain_propagation (P := fun i : s => P i.val) hc
        (fun i => hFs i.val i.property) .refl hpz hzq (hpF rfl), ?_⟩
      let D := {x | x ∈ G → z ∈ G}
      have hD : ∀ i : s, ∀ x ∈ D, x ∈ P i.val → ∀ y ∈ P i.val, A.Reaches x y → y ∈ D := by
        intro i x hx hxi y hyi hxy hy
        exact hx (hGs i.val i.property y hy hyi x hxi hxy)
      exact A.chain_propagation (P := fun i : s => P i.val) hc hD hpz hzq .refl
        (fun h => h) (hqG rfl)
    · rintro ⟨hf,hg⟩
      obtain ⟨_,rfl,hp'⟩ := hFp z hf
      obtain ⟨_,rfl,hq'⟩ := hGq z hg
      exact ⟨hp',hq'⟩
  rw [he]
  exact hF.inter hG

/-- Pass compact diamonds down from any containing relation, without
assuming it agrees with the finite-chain relation. -/
theorem compact_diamonds_of_larger (hl : A.LocalCompactGraphs)
    {J : (ℝ × X) → (ℝ × X) → Prop} (hJ : ∀ ⦃x y⦄, A.Reaches x y → J x y)
    (hd : ∀ p q, IsCompact {z | J p z ∧ J z q}) (p q : ℝ × X) :
    IsCompact {z | A.Reaches p z ∧ A.Reaches z q} :=
  A.compact_diamond_of_enclosure hl p q (hd p q) fun _ h => ⟨hJ h.1,hJ h.2⟩

end PseudoRiemannian.Penrose.SplitAtlas
