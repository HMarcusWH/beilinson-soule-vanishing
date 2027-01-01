import BiColors

/-!
The exterior witness can be made transverse to the intersection of the
two image subgroups, relative to its entire prescribed boundary. Color
each vertex by the pair of its right cosets. A face coming from either
side already has distinct colors by the separation of cycle edges.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open SixPoint.Diagonal SixPoint.Elimination PolyRep WeightProof.WitnessTransfer
open WeightProof.CosetColors
open scoped Classical

namespace WeightProof.Avoid

variable {G H : Type} [Group G] [Group H] {d r n : ℕ} {L J : G →* H}
  {c : ℤ} {z : Chain G} {a : Chain (G × G)} {b : Chain H}

/-- No two distinct vertices of the same simplex lie in one right
coset of the intersection of the two images. -/
def Free (L J : G →* H) (b : Chain H) : Prop :=
  ∀ s ∈ b.support, ∀ x ∈ entries s, ∀ y ∈ entries s,
    x * y⁻¹ ∈ L.range ⊓ J.range → x = y

private def color (L J : G →* H) (x : H) := (view L x, view J x)

private theorem eq_view (P : G →* H) (x y : H) :
    view P x = view P y ↔ x * y⁻¹ ∈ P.range := by
  constructor
  · intro h
    change x ∈ view P y
    rw [← h]
    change x * x⁻¹ ∈ P.range
    rw [mul_inv_cancel]
    exact P.range.one_mem
  · intro h
    ext k
    change k * x⁻¹ ∈ P.range ↔ k * y⁻¹ ∈ P.range
    constructor
    · intro hx
      simpa only [mul_assoc, inv_mul_cancel_left] using P.range.mul_mem hx h
    · intro hy
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
        using P.range.mul_mem hy (P.range.inv_mem h)

private theorem eq_color (x y : H) :
    color L J x = color L J y ↔ x * y⁻¹ ∈ L.range ⊓ J.range := by
  rw [color, color, Prod.mk.injEq, eq_view, eq_view]
  rfl

private theorem config (hi : Set.Infinite (Set.range (view J ∘ L))) :
    Fresh.Config (color L J) := by
  constructor
  · intro S
    obtain ⟨_, ⟨g, rfl⟩, h⟩ := hi.exists_notMem_finset (S.image Prod.snd)
    exact ⟨L g, fun hm => h (Finset.mem_image.mpr ⟨color L J (L g), hm, rfl⟩)⟩
  intro g
  let e (S : Set H) := {k | k * g⁻¹ ∈ S}
  have he : Function.Injective e := by
    intro S T h
    ext k
    have hk := Set.ext_iff.mp h (k * g)
    simpa [e] using hk
  refine ⟨Prod.map e e, ?_, ?_⟩
  · rintro ⟨s,t⟩ ⟨u,v⟩ h
    exact Prod.ext (he (congrArg Prod.fst h)) (he (congrArg Prod.snd h))
  intro x
  simp [color, view, e, mul_assoc]

private theorem mapped {P Q : G →* H} (hu : L.range ⊓ J.range ≤ Q.range)
    (hz : ∀ s ∈ z.support, d < (entries s).card) (h : Separated P Q z) :
    Fresh.Good (color L J) d (push P z) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := Slat.map P) (s := z) ht)
  rw [map_map, entries_map, Finset.card_image_iff.mpr _]
  · exact hz _ hs
  intro x hx y hy he
  apply h _ hs _ hx _ hy
  rw [map_mul, map_inv]
  exact hu ((eq_color _ _).mp he)

/-- Relative repair requires only infinitude of the observed cosets,
and preserves both the input cycle and its diagonal witness. -/
theorem repair (hi : Set.Infinite (Set.range (view J ∘ L)))
    (ht : Witness d L J c z a b) (hc : FreshCircuits.Clean d L z a b)
    (hl : Separated L J z) (hj : Separated J L z) :
    ∃ b', Witness d L J c z a b' ∧ FreshCircuits.Clean d L z a b' ∧ Free L J b' := by
  obtain ⟨hz, ha, hb, ez, ea, eb⟩ := ht
  have hd : ∀ s ∈ z.support, d < (entries s).card := by
    intro s hs
    have hh := hc.1 s hs
    rw [entries_map] at hh
    exact hh.trans_le Finset.card_image_le
  have hbd : Fresh.Good (color L J) (d+1-1) (bd b) := by
    rw [eb, Nat.add_sub_cancel]
    intro t ht
    rcases Finset.mem_union.mp (Finsupp.support_sub ht) with h | h
    · exact mapped inf_le_right hd hl _ h
    · exact mapped inf_le_left hd hj _ (Finsupp.support_smul h)
  obtain ⟨p, hp, _, hgood⟩ := Fresh.color (config hi) hb hbd
  have hg : b - bd p ∈ Graded _ (d+1) := (Graded ..).sub_mem hb (bd_graded hp)
  refine ⟨b - bd p, ⟨hz, ha, hg, ez, ea, by rw [map_sub, bd_bd, sub_zero, eb]⟩,
    ⟨hc.1, hc.2.1, ?_⟩, ?_⟩
  · intro s hs
    have hh := hgood s hs
    rw [entries_map] at hh
    exact hh.trans_le Finset.card_image_le
  intro s hs x hx y hy he
  have hlen : s.len = d+1 := ((Finsupp.mem_supported _ _).mp hg hs).1
  have bound := entries_le s
  have hh := hgood s hs
  rw [entries_map] at hh
  have eq : ((entries s).image (color L J)).card = (entries s).card :=
    le_antisymm Finset.card_image_le (by omega)
  exact Finset.card_image_iff.mp eq hx hy ((eq_color x y).mpr he)

variable (F : Type) [Field F] [Infinite F]

theorem reduce (u : r ≤ n) (v : wedgeRank r ≤ n) (hr : 7 ≤ r)
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F n)}
    (ht : Witness d (liftWedge F v) (SquareGL.pad F u) c z a b) :
    ∃ z' a' b', Witness d (liftWedge F v) (SquareGL.pad F u) c z' a' b' ∧
      FreshCircuits.Clean d (liftWedge F v) z' a' b' ∧
      Separated (liftWedge F v) (SquareGL.pad F u) z' ∧
      Separated (SquareGL.pad F u) (liftWedge F v) z' ∧
      Free (liftWedge F v) (SquareGL.pad F u) b' ∧ z - z' ∈ Boundary _ d := by
  obtain ⟨Z, A, B, h, hc, hl, hj, hz⟩ := BiColors.reduce F u v hr ht
  obtain ⟨B', h', hc', hf⟩ := repair (CosetColors.infinite F u v (by omega)) h hc hl hj
  exact ⟨Z, A, B', h', hc', hl, hj, hf, hz⟩

theorem reduce_wedge (u : r ≤ wedgeRank r) (hr : 7 ≤ r)
    {z : Chain (SquareGL F r)} {a : Chain (SquareGL F r × SquareGL F r)}
    {b : Chain (SquareGL F (wedgeRank r))}
    (ht : Witness d ((wedge r).gl F) (SquareGL.pad F u) c z a b) :
    ∃ z' a' b', Witness d ((wedge r).gl F) (SquareGL.pad F u) c z' a' b' ∧
      FreshCircuits.Clean d ((wedge r).gl F) z' a' b' ∧
      Separated ((wedge r).gl F) (SquareGL.pad F u) z' ∧
      Separated (SquareGL.pad F u) ((wedge r).gl F) z' ∧
      Free ((wedge r).gl F) (SquareGL.pad F u) b' ∧ z - z' ∈ Boundary _ d := by
  have eq : liftWedge F (r := r) le_rfl = (wedge r).gl F := by
    rw [liftWedge, SquareGL.pad_refl, MonoidHom.id_comp]
  rw [← eq] at ht ⊢
  exact reduce F u le_rfl hr ht

#print axioms repair
#print axioms reduce
#print axioms reduce_wedge

end WeightProof.Avoid
