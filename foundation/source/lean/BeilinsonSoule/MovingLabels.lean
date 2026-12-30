module

public import BeilinsonSoule.MovingNaturality

/-!
Two independently indexed letters suffice to transport a sum of
differences of closed packets, with all labels on the first one.
The converse uses specialization into the fixed alphabet.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

abbrev Alphabet (G X : Type*) := X ⊕ ℕ × G

variable {G X : Type*} [Group G] [MulAction G X]

def act (g : G) (x : X) := g • x

def onLetters (g : G) : Alphabet G X → Alphabet G X
  | .inl x => .inl (g • x)
  | .inr (n,h) => .inr (n,g*h)

def evaluate (p : X) : Alphabet G X → X
  | .inl x => x
  | .inr (_,h) => h • p

def inc (x : X) : Alphabet G X := .inl x
def first (g : G) : Alphabet G X := .inr (0,g)
def extra : Alphabet G X := .inr (1,1)

def inject4 : Free (Four X) →ₗ[ℚ] Free (Four (Alphabet G X)) :=
  push (map4 inc)

def packet (g : G) : Free (Four X) →ₗ[ℚ] Free (Five (Alphabet G X)) :=
  (push (tail5 (first g))).comp inject4

def column (g : G) : Free (Four X) →ₗ[ℚ] Free (Five (Alphabet G X)) :=
  D6.comp ((carry (first g) extra).comp inject4)

def twoLetters (G X : Type*) [Group G] [MulAction G X] :
    Submodule ℚ (Free (Five (Alphabet G X))) :=
  fixedMoves onLetters ⊔
    Submodule.span ℚ {v | ∃ (g : G) (q : Four X), column g (atom q) = v}

theorem column_mem (g : G) (c : Free (Four X)) :
    column g c ∈ twoLetters G X :=
  all_atoms (column g) _ (fun q => (le_sup_right :
    Submodule.span ℚ {v | ∃ (h : G) (t : Four X), column h (atom t) = v} ≤
      twoLetters G X) (Submodule.subset_span ⟨g,q,rfl⟩)) c

omit [MulAction G X] in
theorem transport_column (g : G) {c : Free (Four X)} (hc : D4 c = 0) :
    column g c = push (tail5 extra) (inject4 c) - packet g c := by
  apply transport
  unfold inject4
  rw [natural4,hc,map_zero]

theorem same_packet (g h : G) {c : Free (Four X)} (hc : D4 c = 0) :
    packet h c - packet g c ∈ twoLetters G X := by
  have t := (twoLetters G X).sub_mem (column_mem g c) (column_mem h c)
  rw [transport_column g hc,transport_column h hc] at t
  convert t using 1
  abel

theorem packet_action (g h : G) (c : Free (Four X)) :
    push (map5 (onLetters g)) (packet h c) =
      packet (g*h) (push (map4 (act g)) c) := by
  simp only [packet,LinearMap.comp_apply,inject4,push_comp]
  rfl

theorem move_closed (g : G) {c : Free (Four X)} (hc : D4 c = 0) :
    packet (1:G) (push (map4 (act g)) c - c) ∈ twoLetters G X := by
  have r : push (map5 (onLetters g)) (packet g⁻¹ c) - packet g⁻¹ c ∈ twoLetters G X :=
    (le_sup_left : fixedMoves onLetters ≤ twoLetters G X) (Submodule.subset_span ⟨g,_,rfl⟩)
  rw [packet_action,mul_inv_cancel] at r
  have v := (twoLetters G X).add_mem r (same_packet 1 g⁻¹ hc)
  rwa [sub_add_sub_cancel,← map_sub] at v

theorem two_suffice {c : Free (Four X)} (hc : c ∈ closedMoves (act (G:=G))) :
    packet (1:G) c ∈ twoLetters G X := by
  suffices h : closedMoves (act (G:=G) (X:=X)) ≤ (twoLetters G X).comap (packet 1) from h hc
  apply Submodule.span_le.mpr
  rintro _ ⟨g,b,hb,rfl⟩
  exact move_closed g hb

theorem specialize_packet (p : X) (g : G) (c : Free (Four X)) :
    push (map5 (evaluate p)) (packet g c) = push (tail5 (g • p)) c := by
  simp only [packet,LinearMap.comp_apply,inject4,push_comp]
  rfl

theorem specialize_action (p : X) (g : G) (z : Free (Five (Alphabet G X))) :
    push (map5 (evaluate p)) (push (map5 (onLetters g)) z) =
      push (map5 (act g)) (push (map5 (evaluate p)) z) := by
  rw [push_comp,push_comp]
  have e (x : Alphabet G X) : evaluate p (onLetters g x) = act g (evaluate p x) := by
    rcases x with x | ⟨i,h⟩
    · rfl
    · exact mul_smul g h p
  congr 2
  funext x
  rcases x with ⟨⟨a,b,c,d⟩,s⟩
  simp only [Function.comp_apply,map5,map4,e]

def allLetters (G X : Type*) [Group G] [MulAction G X] :
    Submodule ℚ (Free (Five (Alphabet G X))) :=
  fixedMoves onLetters ⊔ LinearMap.range D6

theorem two_le_all : twoLetters G X ≤ allLetters G X := by
  apply sup_le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨g,q,rfl⟩
  exact ⟨_,rfl⟩

theorem specialize_all (p : X) (z : Free (Five (Alphabet G X))) (hz : z ∈ allLetters G X) :
    D5 (push (map5 (evaluate p)) z) ∈ closedMoves (act (G:=G)) := by
  have m : allLetters G X ≤
      (closedMoves (act (G:=G) (X:=X))).comap (D5.comp (push (map5 (evaluate p)))) := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨g,v,rfl⟩
      change D5 (push (map5 (evaluate p)) (push (map5 (onLetters g)) v - v)) ∈ closedMoves (act (G:=G))
      rw [map_sub,specialize_action,map_sub,natural5]
      exact Submodule.subset_span ⟨g,_,D4_D5 _,rfl⟩
    · rintro _ ⟨v,rfl⟩
      change D5 (push (map5 (evaluate p)) (D6 v)) ∈ closedMoves (act (G:=G))
      rw [← natural6,D5_D6]
      exact Submodule.zero_mem _
  exact m hz

theorem necessary (p : X) {c : Free (Four X)} (hc : D4 c = 0)
    (h : packet (1:G) c ∈ allLetters G X) : c ∈ closedMoves (act (G:=G)) := by
  simpa only [specialize_packet,face_tail,hc,map_zero,zero_add] using specialize_all p _ h

theorem minimal (p : X) {c : Free (Four X)} (hc : D4 c = 0) :
    packet (1:G) c ∈ allLetters G X ↔ packet (1:G) c ∈ twoLetters G X :=
  ⟨fun h => two_suffice (necessary p hc h), fun h => two_le_all h⟩

end BeilinsonSoule.Moving
