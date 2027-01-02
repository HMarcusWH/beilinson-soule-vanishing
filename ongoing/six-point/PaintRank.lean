import PaintExact
import PaintBasis
import FramePadding

/-!
An alternating configuration criterion for the image of one step of padding, in all positive degrees.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


open Matrix Module WeightProof.Polar

variable {F : Type} [Field F] {m : ℕ}


open WeightProof.Grid WeightProof.Integral
open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate

theorem choices {B : Design G V} (hr : room B d) (z : Chain G) :
    ∃ (S : Finset G) (A : List V) (b : V), Within S z ∧ A.length = d ∧ Ready B S (A ++ [b]) := by
  let S := z.support.biUnion entries
  obtain ⟨K,hK,ha⟩ := find_ready hr S (le_refl _)
  have hh : ∃ A b, K = A ++ [b] := by
    have hh := List.reverse_reverse K
    generalize K.reverse = U at hh
    cases U with
    | nil => simp at hh;rw [hh] at hK;simp at hK
    | cons b A => exact ⟨A.reverse,b,by rw [← hh,List.reverse_cons]⟩
  obtain ⟨A,b,h⟩ := hh
  rw [h] at hK ha
  exact ⟨S,A,b,fun s hs _ h => Finset.mem_biUnion.mpr ⟨s,hs,h⟩,by simpa using hK,ha⟩

theorem last_image (F : Type) [Field F] (n d : ℕ) :
    LinearMap.range (fwd d (Last F n).subtype) =
    LinearMap.range (fwd d (SquareGL.pad F (Nat.le_succ n))) := by
  apply le_antisymm
  · rw [last_fwd]
    rintro _ ⟨x,rfl⟩
    rw [← fwd_fwd]
    exact ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩
  refine ⟨fwd d (liftPad F n) x,?_⟩
  rw [fwd_fwd]
  rfl

theorem clear_iff [Infinite F] {z : Chain (Single F (n+1))} {S : Finset (Single F (n+1))}
    {A : List (Vec F (n+1))} {b : Vec F (n+1)} (hd : 0 < d) (hz : z ∈ Cycle _ d)
    (hw : Within S z) (hp : A.length = d) (ha : Ready (arbitraryRows F (n+1)) S (A ++ [b])) :
    ClearAt (arbitraryRows F (n+1)) d b A z ↔
      cl d ⟨z,hz⟩ ∈ LinearMap.range (fwd d (SquareGL.pad F (Nat.le_succ n))) := by
  rw [← last_image]
  exact exact_at hd (room_all F (by omega) _) (general_rise F _ _) (general_ordered F _)
    (general_base (by omega) (last_base F n)) hz hw hp ha

def Reduces (z : Cycle (Single F n) d) : Prop :=
  ∃ (S : Finset (Single F n)) (A : List (Vec F n)) (b : Vec F n),
    Within S z.val ∧ A.length = d ∧ Ready (arbitraryRows F n) S (A ++ [b]) ∧
      ClearAt (arbitraryRows F n) d b A z.val

theorem reduces_iff [Infinite F] (hd : 0 < d) (z : Cycle (Single F (n+1)) d) :
    Reduces z ↔ cl d z ∈ LinearMap.range (fwd d (SquareGL.pad F (Nat.le_succ n))) := by
  constructor
  · rintro ⟨S,A,b,hw,hp,ha,hc⟩
    exact (clear_iff hd z.property hw hp ha).mp hc
  intro h
  obtain ⟨S,A,b,hw,hp,ha⟩ := choices (room_all F (Nat.succ_pos n) d) z.val
  exact ⟨S,A,b,hw,hp,ha,(clear_iff hd z.property hw hp ha).mpr h⟩

#print axioms choices
#print axioms last_image
#print axioms clear_iff
#print axioms reduces_iff

end WeightProof.Frame
