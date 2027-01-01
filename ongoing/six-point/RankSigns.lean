import FrameRows

/-!
An explicit alternating operator on ordered marks. No enumeration of permutations is needed.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {M N U : Type} [AddCommGroup M] [AddCommGroup N]

def Signed (h : List V → M) := ∀ (I : List V) (x y : V) (L : List V),
  h (I ++ y::x::L) = -h (I ++ x::y::L)

theorem signed_cons {h : List V → M} (hh : Signed h) (a : V) :
    Signed fun L => h (a::L) := fun I x y L => hh (a::I) x y L

theorem signed_faces {h : List V → M} (hh : Signed h) : Signed (faces h) := by
  intro I
  induction I generalizing h with
  | nil =>
    intro x y L
    exact faces_flip (by simp : 2 ≤ (x::y::L).length) (fun K _ _ hk => by
      match K with
      | [] | [_] => simp at hk
      | a::b::K => exact hh [] a b K)
  | cons a I ih =>
    intro x y L
    rw [List.cons_append,List.cons_append,faces,faces,hh,ih (signed_cons hh a)]
    abel

def collect (h : V → List V → M) : List V → M
  | [] => 0
  | a::L => h a L - collect (fun b K => h b (a::K)) L

theorem collect_neg (h : V → List V → M) (L : List V) :
    collect (fun a K => -h a K) L = -collect h L := by
  induction L generalizing h with
  | nil => exact (neg_zero).symm
  | cons a L ih => rw [collect,collect,ih];abel

theorem collect_map (f : M →+ N) (h : V → List V → M) (L : List V) :
    f (collect h L) = collect (fun a K => f (h a K)) L := by
  induction L generalizing h with
  | nil => exact map_zero f
  | cons a L ih => rw [collect,map_sub,collect,ih]

theorem collect_list (f : U → V) (h : V → List V → M) (L : List U) :
    collect h (L.map f) = collect (fun a K => h (f a) (K.map f)) L := by
  induction L generalizing h with
  | nil => rfl
  | cons a L ih => rw [List.map_cons,collect,collect,ih];rfl

theorem collect_congr {f g : V → List V → M} {L : List V}
    (h : ∀ a K, (a::K).Perm L → f a K = g a K) : collect f L = collect g L := by
  induction L generalizing f g with
  | nil => rfl
  | cons a L ih =>
    rw [collect,collect,h _ _ (List.Perm.refl _)]
    congr 1
    exact ih fun b K hk => h _ _ ((List.Perm.swap a b K).trans (hk.cons a))

theorem signed_collect {h : V → List V → M} (hh : ∀ a, Signed (h a)) : Signed (collect h) := by
  intro I
  induction I generalizing h with
  | nil =>
    intro x y L
    have he : (fun a K => h a (y::x::K)) = (fun a K => -h a (x::y::K)) :=
      funext fun a => funext (hh a [] x y)
    rw [List.nil_append,List.nil_append,collect,collect,collect,collect,he,collect_neg]
    abel
  | cons a I ih =>
    intro x y L
    rw [List.cons_append,List.cons_append,collect,collect,hh a,
      ih (fun b => signed_cons (hh b) a)]
    abel

theorem collect_signed {h : List V → M} (hh : Signed h) (L : List V) :
    collect (fun a K => h (a::K)) L = L.length • h L := by
  induction L generalizing h with
  | nil => exact (zero_smul _ _).symm
  | cons a L ih =>
    have he : (fun b K => h (b::a::K)) = (fun b K => -h (a::b::K)) :=
      funext fun b => funext (hh [] a b)
    rw [collect,he,collect_neg,ih (signed_cons hh a),List.length_cons,add_smul,one_smul]
    abel

#print axioms signed_cons
#print axioms signed_faces
#print axioms collect_neg
#print axioms collect_map
#print axioms collect_list
#print axioms collect_congr
#print axioms signed_collect
#print axioms collect_signed

end WeightProof.Frame
