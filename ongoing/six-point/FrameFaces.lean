import ShearOperator

/-!
Alternating deletion on lists of auxiliary marks, including the empty
list. Skewness in the first two positions suffices at every stage.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

def faces (h : List V → M) : List V → M
  | [] => 0
  | a::L => h L - faces (fun K => h (a::K)) L

theorem faces_sub (h f : List V → M) (L : List V) :
    faces (fun K => h K - f K) L = faces h L - faces f L := by
  induction L generalizing h f with
  | nil => simp [faces]
  | cons a L ih =>
    rw [faces,faces,faces,ih]
    abel

theorem faces_sq (h : List V → M) (L : List V) : faces (faces h) L = 0 := by
  induction L generalizing h with
  | nil => rfl
  | cons a L ih =>
    rw [faces]
    change faces h L - faces (fun K => h K - faces (fun J => h (a::J)) K) L = 0
    rw [faces_sub,ih,sub_zero,sub_self]

theorem faces_map (f : M →+ N) (h : List V → M) (L : List V) :
    f (faces h L) = faces (fun K => f (h K)) L := by
  induction L generalizing h with
  | nil => exact map_zero f
  | cons a L ih => rw [faces,faces,map_sub,ih]

theorem faces_list {U : Type} (f : U → V) (h : List V → M) (L : List U) :
    faces h (L.map f) = faces (fun K => h (K.map f)) L := by
  induction L generalizing h with
  | nil => rfl
  | cons a L ih => rw [List.map_cons,faces,faces,ih];rfl

theorem faces_congr {h f : List V → M} {L : List V}
    (he : ∀ K : List V, K.Sublist L → K.length + 1 = L.length → h K = f K) :
    faces h L = faces f L := by
  induction L generalizing h f with
  | nil => rfl
  | cons a L ih =>
    rw [faces,faces,he L ((List.Sublist.refl L).cons _) rfl]
    congr 1
    exact ih fun K hK hl => he _ (hK.cons_cons a) (by simp [hl])

theorem faces_zero {h : List V → M} {L : List V}
    (he : ∀ K : List V, K.Sublist L → K.length + 1 = L.length → h K = 0) :
    faces h L = 0 := by
  rw [faces_congr (f := fun _ => 0) he]
  clear he h
  induction L with
  | nil => rfl
  | cons a L ih => rw [faces,ih,sub_zero]

def flip : List V → List V
  | a::b::L => b::a::L
  | L => L

theorem flip_invol (L : List V) : flip (flip L) = L := by
  match L with
  | [] | [_] | _::_::_ => rfl

theorem flip_list {U : Type} (f : U → V) (L : List U) :
    flip (L.map f) = (flip L).map f := by
  match L with
  | [] | [_] | _::_::_ => rfl

theorem flip_length (L : List V) : (flip L).length = L.length := by
  match L with
  | [] | [_] | _::_::_ => rfl

theorem faces_neg (h : List V → M) (L : List V) :
    faces (fun K => -h K) L = -faces h L := by
  induction L generalizing h with
  | nil => exact (neg_zero).symm
  | cons a L ih => rw [faces,faces,ih];abel

theorem faces_flip {h : List V → M} {L : List V} (hp : 2 ≤ L.length)
    (he : ∀ K : List V, K.Sublist L → K.length+1 = L.length → 2 ≤ K.length →
      h (flip K) = -h K) : faces h (flip L) = -faces h L := by
  match L with
  | [] | [_] => simp at hp
  | a::b::L =>
    have hh : faces (fun K => h (b::a::K)) L = -faces (fun K => h (a::b::K)) L := by
      rw [← faces_neg]
      exact faces_congr fun K hK hl =>
        he _ ((hK.cons_cons b).cons_cons a) (by simp [hl]) (by simp)
    rw [flip,faces,faces,faces,faces,hh]
    abel

#print axioms faces_sub
#print axioms faces_sq
#print axioms faces_map
#print axioms faces_list
#print axioms faces_congr
#print axioms faces_zero
#print axioms flip_invol
#print axioms flip_list
#print axioms flip_length
#print axioms faces_neg
#print axioms faces_flip

end WeightProof.Frame
