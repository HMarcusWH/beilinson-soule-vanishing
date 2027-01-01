import RayTest

/-!
Allow repeated points. Alternation makes the cocycle identity and invariance automatic at every collision.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Rays

open WeightProof.Frame WeightProof.OneCycle WeightProof.Polar WeightProof.Integral Matrix

variable {F : Type} [Field F] {v w : Vec F 2} {k d : ℕ}

variable {A : Label F} {L : List (Label F)} {S : Finset (SGroup F 2)} {t : List (Label F) → ℚ}

theorem signed_nodup {V : Type} {h : List V → ℚ} (hs : Signed h) (K : List V)
    (hk : ¬K.Nodup) : h K = 0 := by
  induction K generalizing h with
  | nil => exact False.elim (hk List.nodup_nil)
  | cons a K ih =>
    by_cases ha : a ∈ K
    · obtain ⟨I,J,rfl⟩ := List.append_of_mem ha
      have hh := signed_jump hs a a I J
      linarith
    exact ih (signed_cons hs a) (fun h => hk (List.nodup_cons.mpr ⟨ha,h⟩))

def repeated (F : Type) [Field F] : Design (SGroup F 2) (Label F) where
  act := (plane F).act
  unit := (plane F).unit
  mult := (plane F).mult
  good L := ∀ A ∈ L, Point A
  empty := by simp
  transport _ h g := by
    intro A ha
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
    exact turn_point g.val (h B hB)
  sub hk hl A h := hl A (hk.subset h)
  turn := by
    intro K h A hA
    apply h A
    match K with
    | [] | [_] => exact hA
    | x::y::K => exact (List.Perm.swap _ _ _).mem_iff.mp hA

theorem repeated_room (F : Type) [Field F] (d : ℕ) : room (repeated F) d := by
  intro _
  refine ⟨pole F 1,fun K _ h _ A ha => ?_⟩
  rcases List.mem_cons.mp ha with rfl|ha
  · exact pole_point _ _
  exact h A ha

theorem repeated_config (ht : Config (plane F) d t) : Config (repeated F) d t := by
  refine ⟨ht.sign,?_,?_⟩
  · intro K hk u
    by_cases hn : K.Nodup
    · exact ht.inv K ⟨⟨hn,hk.1⟩,hk.2⟩ u
    rw [signed_nodup ht.sign K hn,move,signed_nodup ht.sign _ (fun h => hn h.of_map)]
  intro K hk
  by_cases hn : K.Nodup
  · exact ht.closed K ⟨⟨hn,hk.1⟩,hk.2⟩
  exact signed_nodup (signed_faces ht.sign) K hn

theorem same_pool (S : Finset (SGroup F 2)) (L : List (Label F)) :
    pool (repeated F) S L = pool (plane F) S L := by
  induction L with
  | nil => rfl
  | cons A L ih => rw [pool,ih];rfl

theorem repeat_ready (h : Ready (plane F) S L) : Ready (repeated F) S L := by
  induction L with
  | nil => trivial
  | cons A L ih =>
    refine ⟨ih h.1,fun K hk => ?_⟩
    rw [same_pool] at hk
    exact (show Admissible K from h.2 _ hk).2

theorem constant_ready (h : Point A) (S : Finset (SGroup F 2)) (d : ℕ) :
    Ready (repeated F) S (List.replicate d A ++ [A]) := by
  suffices hh : ∀ k, Ready (repeated F) S (List.replicate k A) from by
    simpa only [List.replicate_succ',List.replicate_zero] using hh (d+1)
  intro k
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    refine ⟨ih,fun K hk => ?_⟩
    obtain ⟨u,_,hK⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp hK
    intro C hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact turn_point u.val h
    exact ready_good ih hi C hc

#print axioms signed_nodup
#print axioms repeated_room
#print axioms repeated_config
#print axioms same_pool
#print axioms repeat_ready
#print axioms constant_ready

end WeightProof.Rays
