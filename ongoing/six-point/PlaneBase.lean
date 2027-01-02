import PlaneMarks
import RankGeneral

/-!
The plane is transitive on pairs, and acts on independent triples by every permutation.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Plane

open WeightProof.Frame WeightProof.Rays WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 3} {d q : ℕ}

theorem pole_pair (F : Type) [Field F] : Base (space F) 2 [pole F 2,pole F 1] := by
  constructor
  · refine ⟨⟨by simp [(poles F).eq_iff],?_⟩,rfl⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> exact pole_point _ _
  intro L hL
  have hh := hL.2
  match L with
  | [] | [_] | _::_::_::_ => simp at hh
  | [A,C] =>
    have h : Admissible [A,C] := hL.1
    have he : A ≠ C := by simpa using h.1
    obtain ⟨g,ha,hc⟩ := transitive_pair (h.2 A (by simp)) (h.2 C (by simp)) he
    exact ⟨g,show [turn g (pole F 2),turn g (pole F 1)] = [A,C] by rw [ha,hc]⟩

theorem pole_first (F : Type) [Field F] : Base (space F) 1 [pole F 2] := by
  constructor
  · refine ⟨⟨by simp,fun x hx => ?_⟩,rfl⟩
    rw [List.mem_singleton] at hx
    rw [hx];exact pole_point _ _
  intro L hL
  have hh := hL.2
  match L with
  | [] | _::_::_ => simp at hh
  | [A] =>
    by_cases he : A = pole F 2
    · exact ⟨1,by rw [move_one,he]⟩
    have h : Admissible [A] := hL.1
    obtain ⟨g,ha,_⟩ := transitive_pair (h.2 A (by simp)) (pole_point _ _) he
    exact ⟨g,show [turn g (pole F 2)] = [A] by rw [ha]⟩

def tri (F : Type) [Field F] := [pole F 2,pole F 1,pole F 0]

theorem tri_full (F : Type) [Field F] : Full (space F) 3 (tri F) := by
  refine ⟨⟨by simp [tri,(poles F).eq_iff],?_⟩,rfl⟩
  intro x hx
  simp [tri] at hx
  rcases hx with rfl|rfl|rfl <;> exact pole_point _ _

theorem map_perm {U V : Type} (f : U → V) {L J : List V} (hp : L.Perm J)
    {K : List U} (hk : K.map f = J) : ∃ I : List U, I.Perm K ∧ I.map f = L := by
  induction hp generalizing K with
  | nil =>
    have : K = [] := by simpa using hk
    subst K
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons a _ ih =>
    match K with
    | [] => simp at hk
    | b::K =>
      rw [List.map_cons,List.cons.injEq] at hk
      obtain ⟨I,hi,he⟩ := ih hk.2
      exact ⟨b::I,hi.cons _,by rw [List.map_cons,hk.1,he]⟩
  | swap a b J =>
    match K with
    | [] | [_] => simp at hk
    | v::w::K =>
      simp only [List.map_cons,List.cons.injEq] at hk
      exact ⟨w::v::K,List.Perm.swap _ _ _,by simp [hk.1,hk.2.1,hk.2.2]⟩
  | trans _ _ ih ih' =>
    obtain ⟨I,hi,he⟩ := ih' hk
    obtain ⟨A,ha,hA⟩ := ih he
    exact ⟨A,ha.trans hi,hA⟩

theorem move_map (g : Single F 3) (L : List (Vec F 3)) :
    move (space F) g (L.map lineOf) = (L.map (rowAct g)).map lineOf := by
  change (L.map lineOf).map (turn g) = _
  rw [List.map_map,List.map_map]
  exact congrArg (fun f => L.map f) (funext fun v => turn_line g v)

theorem tri_rows {L : List (Vec F 3)} (hl : IndependentRows L) (hp : L.length = 3) :
    ∃ g : Single F 3, move (space F) g (tri F) = L.map lineOf := by
  let P := [(2 : Fin 3),1,0]
  have hb := axes_base F (A := P) (by decide)
  obtain ⟨g,hg⟩ := hb.2 L ⟨hl,hp⟩
  change (axes F P).map (rowAct g) = L at hg
  refine ⟨g,?_⟩
  change move (space F) g ((axes F P).map lineOf) = _
  rw [move_map,hg]

theorem tri_turns (F : Type) [Field F] : Turns (space F) (tri F) := by
  intro J hj
  let P := [(2 : Fin 3),1,0]
  have hb := axes_base F (A := P) (by decide)
  obtain ⟨L,hL,rfl⟩ := map_perm lineOf hj (K := axes F P) rfl
  exact tri_rows (indep_perm hL hb.1.1) (hL.length_eq.trans hb.1.2)

#print axioms pole_pair
#print axioms pole_first
#print axioms tri_full
#print axioms map_perm
#print axioms move_map
#print axioms tri_rows
#print axioms tri_turns

end WeightProof.Plane
