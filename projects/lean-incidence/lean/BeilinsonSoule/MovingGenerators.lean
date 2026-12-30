module

public import BeilinsonSoule.MovingCriterion

/-!
The variable labels in the small menu may be further restricted to the
identity and generators of the acting group. No condition on the size of
the generators or the group is needed.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

variable {G X : Type*} [Group G] [MulAction G X]

theorem act_mul (g h : G) (c : Free (Four X)) :
    push (map4 (act (g*h))) c = push (map4 (act g)) (push (map4 (act h)) c) := by
  rw [push_comp]
  congr 2
  funext x
  rcases x with ⟨a,b,c,d⟩
  simp only [Function.comp_apply,map4,act,mul_smul]

theorem act_id (c : Free (Four X)) :
    push (map4 (act (1:G))) c = c := by
  have e : map4 (act (1:G) (X:=X)) = id := by
    funext x
    rcases x with ⟨a,b,c,d⟩
    simp [map4,act]
  rw [e,push_id]

def allowed (S : Submodule ℚ (Free (Five (Alphabet G X)))) : Subgroup G where
  carrier := {g | ∀ c : Free (Four X), D4 c = 0 →
    packet (1:G) (push (map4 (act g)) c - c) ∈ S}
  one_mem' := by
    intro c _
    rw [act_id,sub_self,map_zero]
    exact S.zero_mem
  mul_mem' := by
    intro g h hg hh c hc
    have r := hg (push (map4 (act h)) c) (by rw [natural4,hc,map_zero])
    have e := S.add_mem r (hh c hc)
    rwa [← map_add,sub_add_sub_cancel,← act_mul] at e
  inv_mem' := by
    intro g hg c hc
    have r := S.neg_mem (hg (push (map4 (act g⁻¹)) c) (by rw [natural4,hc,map_zero]))
    rwa [← act_mul,mul_inv_cancel,act_id,← map_neg,neg_sub] at r

def generatedMenu (U : Set G) (X : Type*) [MulAction G X] :=
  fixedMoves onLetters ⊔ alt5 (Alphabet G X) ⊔
    Submodule.span ℚ {v | ∃ (g : G) (_ : g ∈ insert 1 U) (q : Four X), column g (atom q) = v}

theorem menu_fixed (U : Set G) : fixedMoves onLetters ≤ generatedMenu U X :=
  le_sup_left.trans le_sup_left

theorem menu_column {U : Set G} {g : G} (h : g ∈ insert 1 U) (b : Free (Four X)) :
    column g b ∈ generatedMenu U X := by
  apply all_atoms (column g)
  intro x
  apply Submodule.mem_sup.mpr
  exact ⟨0,Submodule.zero_mem _,_,Submodule.subset_span ⟨g,h,x,rfl⟩,zero_add _⟩

theorem generator {U : Set G} {g : G} (h : g ∈ U) :
    g ∈ allowed (generatedMenu U X) := by
  suffices hh : g⁻¹ ∈ allowed (generatedMenu U X) from inv_inv g ▸
    (allowed (generatedMenu U X)).inv_mem hh
  intro c hc
  have r : push (map5 (onLetters g⁻¹)) (packet g c) - packet g c ∈ generatedMenu U X :=
    menu_fixed U (Submodule.subset_span ⟨g⁻¹,_,rfl⟩)
  rw [packet_action,inv_mul_cancel] at r
  have t := (generatedMenu U X).sub_mem
    (menu_column (Set.mem_insert (1:G) U) c)
    (menu_column (Set.mem_insert_of_mem 1 h) c)
  rw [transport_column _ hc,transport_column _ hc] at t
  have eq : packet g c - packet (1:G) c ∈ generatedMenu U X := by
    convert t using 1
    abel
  have v := (generatedMenu U X).add_mem r eq
  rwa [sub_add_sub_cancel,← map_sub] at v

theorem generators_suffice {U : Set G} (gen : Subgroup.closure U = ⊤)
    {c : Free (Four X)} (h : c ∈ closedMoves (act (G:=G))) :
    packet (1:G) c ∈ generatedMenu U X := by
  have all : Subgroup.closure U ≤ allowed (generatedMenu U X) :=
    (Subgroup.closure_le _).mpr (fun _ hg => generator hg)
  rw [gen] at all
  suffices e : closedMoves (act (G:=G) (X:=X)) ≤
      (generatedMenu U X).comap (packet (1:G)) from e h
  apply Submodule.span_le.mpr
  rintro _ ⟨g,b,hb,rfl⟩
  have m : g ∈ allowed (generatedMenu U X) := all (Subgroup.mem_top g)
  exact m b hb

theorem menu_le {U : Set G} : generatedMenu U X ≤ twoAlt G X := by
  refine sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨g,_,q,rfl⟩
  exact (le_sup_left : twoLetters G X ≤ twoAlt G X) (column_mem g (atom q))

theorem generators_iff (p : X) {U : Set G} (gen : Subgroup.closure U = ⊤)
    {c : Free (Four X)} (hc : D4 c = 0) :
    packet (1:G) c ∈ allAlt G X ↔ packet (1:G) c ∈ generatedMenu U X := by
  refine ⟨fun h => ?_, fun h => easy (menu_le h)⟩
  have s := two_alt_necessary p hc h
  rw [identified,Submodule.map_sup,closedMoves_eq p] at s
  obtain ⟨b,hb,_,⟨q,hq,rfl⟩,rfl⟩ := Submodule.mem_sup.mp s
  rw [map_add]
  refine (generatedMenu U X).add_mem (generators_suffice gen hb) ?_
  have le : alt5 (Alphabet G X) ≤ generatedMenu U X := le_sup_right.trans le_sup_left
  exact le (alt_tail (first 1) (alt4_image inc (alt_boundary hq)))

end BeilinsonSoule.Moving
