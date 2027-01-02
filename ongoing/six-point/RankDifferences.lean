import FrameRows

/-!
Rectangular differences of a function of lists. Terms missing a position cancel.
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

def corner : List (V × V) → List V → Prop
  | [],K => K = []
  | (a,b)::L,K => ∃ c J, K=c::J ∧ (c=a ∨ c=b) ∧ corner L J

def variation (h : List V → M) : List (V × V) → M
  | [] => h []
  | (a,b)::L => variation (fun K => h (a::K)) L - variation (fun K => h (b::K)) L

theorem corner_length {A : List (V × V)} {L : List V} (h : corner A L) :
    L.length = A.length := by
  induction A generalizing L with
  | nil => rw [show L = [] from h];rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨c,J,rfl,_,hj⟩ := h
    exact congrArg Nat.succ (ih hj)

theorem variation_congr {f h : List V → M} {A : List (V × V)}
    (he : ∀ K, corner A K → f K = h K) : variation f A = variation h A := by
  induction A generalizing f h with
  | nil => exact he _ rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    rw [variation,variation]
    exact congrArg₂ (· - ·)
      (ih fun K hk => he _ ⟨a,K,rfl,.inl rfl,hk⟩)
      (ih fun K hk => he _ ⟨b,K,rfl,.inr rfl,hk⟩)

theorem variation_sub (f h : List V → M) (A : List (V × V)) :
    variation (fun K => f K - h K) A = variation f A - variation h A := by
  induction A generalizing f h with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    rw [variation,variation,variation,ih,ih];abel

theorem variation_zero {h : List V → M} {A : List (V × V)}
    (he : ∀ K, corner A K → h K = 0) : variation h A = 0 := by
  rw [variation_congr (h := fun _ => 0) he]
  clear he h
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    rw [variation,ih,sub_self]

theorem variation_faces (h : List V → M) (A : List (V × V)) :
    variation (faces h) A = 0 := by
  induction A generalizing h with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    rw [variation]
    change variation (fun K => h K - faces (fun J => h (a::J)) K) A -
      variation (fun K => h K - faces (fun J => h (b::J)) K) A = 0
    rw [variation_sub,variation_sub,ih,ih,sub_self]

theorem variation_cone (h : List V → M) (A : List (V × V)) (v : V) :
    variation (fun K => faces h (v::K)) A = variation h A := by
  change variation (fun K => h K - faces (fun J => h (v::J)) K) A = _
  rw [variation_sub,variation_faces,sub_zero]

theorem corner_first (A : List (V × V)) : corner A (A.map Prod.fst) := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    exact ⟨a,_,rfl,.inl rfl,ih⟩

theorem variation_point {h : List V → M} {A : List (V × V)}
    (he : ∀ K, corner A K → K ≠ A.map Prod.fst → h K = 0) :
    variation h A = h (A.map Prod.fst) ∨ ∃ p ∈ A, p.1 = p.2 := by
  induction A generalizing h with
  | nil => exact .inl rfl
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    by_cases hab : a = b
    · exact .inr ⟨(a,b),List.mem_cons_self,hab⟩
    rw [variation]
    rcases ih (h := fun K => h (a::K)) (fun K hk hh => he _ ⟨a,K,rfl,.inl rfl,hk⟩
      (fun ht => hh (List.cons.inj ht).2)) with hs|⟨p,hp,hp'⟩
    · left
      rw [hs,variation_zero (h := fun K => h (b::K)) (fun K hk =>
        he _ ⟨b,K,rfl,.inr rfl,hk⟩ (fun ht => hab (List.cons.inj ht).1.symm)),sub_zero]
      rfl
    exact .inr ⟨_,List.mem_cons_of_mem _ hp,hp'⟩

#print axioms corner_length
#print axioms variation_congr
#print axioms variation_sub
#print axioms variation_zero
#print axioms variation_faces
#print axioms variation_cone
#print axioms corner_first
#print axioms variation_point

end WeightProof.Frame
