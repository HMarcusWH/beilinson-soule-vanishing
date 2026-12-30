module

public import BeilinsonSoule.MovingAlternation

/-!
Comparison of the fixed alternating problem, the unrestricted labelled
problem, and a menu with exactly two independent indices. In the small menu
only one letter carries a variable projectivity. The group is arbitrary.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {G X : Type*} [Group G] [MulAction G X]

def identified (G X : Type*) [Group G] [MulAction G X] :=
  fixedMoves (act (G:=G)) ⊔ alt5 X

def twoAlt (G X : Type*) [Group G] [MulAction G X] :=
  twoLetters G X ⊔ alt5 (Alphabet G X)

def allAlt (G X : Type*) [Group G] [MulAction G X] :=
  allLetters G X ⊔ alt5 (Alphabet G X)

theorem easy : twoAlt G X ≤ allAlt G X := sup_le_sup_right two_le_all _

theorem two_alt_suffice (p : X) {c : Free (Four X)}
    (h : c ∈ (identified G X).map D5) :
    packet (1:G) c ∈ twoAlt G X := by
  rw [identified,Submodule.map_sup,closedMoves_eq p] at h
  obtain ⟨b,hb,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,two_suffice hb,_,
    alt_tail (first 1) (alt4_image inc (alt_boundary hq)),rfl⟩

theorem alt_specialize (p : X) {z : Free (Five (Alphabet G X))} (h : z ∈ allAlt G X) :
    D5 (push (map5 (evaluate p)) z) ∈ (identified G X).map D5 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add,map_add,identified,Submodule.map_sup,closedMoves_eq p]
  exact Submodule.mem_sup.mpr ⟨_,specialize_all p a ha,_,
    Submodule.mem_map_of_mem (alt5_image (evaluate p) hb),rfl⟩

theorem two_alt_necessary (p : X) {c : Free (Four X)} (hc : D4 c = 0)
    (h : packet (1:G) c ∈ allAlt G X) : c ∈ (identified G X).map D5 := by
  simpa only [specialize_packet,face_tail,hc,map_zero,zero_add] using alt_specialize p h

theorem two_alt (p : X) {c : Free (Four X)} (hc : D4 c = 0) :
    packet (1:G) c ∈ allAlt G X ↔ packet (1:G) c ∈ twoAlt G X :=
  ⟨fun h => two_alt_suffice p (two_alt_necessary p hc h), fun h => easy h⟩

theorem fixed_iff_two (p : X) (z : Free (Five X)) :
    (∃ r ∈ identified G X, ∃ y, r + D6 y = z) ↔
      packet (1:G) (D5 z) ∈ twoAlt G X := by
  rw [← obstruction p]
  exact ⟨two_alt_suffice p,fun h => two_alt_necessary p (D4_D5 z) (easy h)⟩

/-- No smallness condition on the support of the fixed cycle is imposed. -/
theorem full_criterion (p : X) (T : Submodule ℚ (Free (Four X))) :
    (∀ z, D5 z ∈ T → ∃ r ∈ identified G X, ∃ y, r + D6 y = z) ↔
      (∀ c ∈ T, D4 c = 0 → packet (1:G) c ∈ twoAlt G X) := by
  rw [descent p]
  exact ⟨fun h c hc eq => two_alt_suffice p (h c hc eq),
    fun h c hc eq => two_alt_necessary p eq (easy (h c hc eq))⟩

end BeilinsonSoule.Moving
