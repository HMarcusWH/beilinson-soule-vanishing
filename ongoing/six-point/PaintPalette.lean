import RankGeneral
import AnchorCarrier

/-!
Choosing a finite collection of generic rows that works simultaneously for the labels of a cycle.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}

variable {S : Finset G} {A : List V} {a b : V} {z : Chain G}

def pool (B : Design G V) (S : Finset G) : List V → Finset (List V)
  | [] => {[]}
  | a::A => S.biUnion fun u => (pool B S A).image (List.cons (B.act u a))

theorem pool_cons {u : G} (hu : u ∈ S) (hl : L ∈ pool B S A) :
    B.act u a::L ∈ pool B S (a::A) :=
  Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨L,hl,rfl⟩⟩

theorem pool_length (h : L ∈ pool B S A) : L.length = A.length := by
  induction A generalizing L with
  | nil => simp [pool] at h; simp [h]
  | cons a A ih =>
    obtain ⟨_,_,hh⟩ := Finset.mem_biUnion.mp h
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hh
    simp [ih hJ]

def Ready (B : Design G V) (S : Finset G) : List V → Prop
  | [] => True
  | a::A => Ready B S A ∧ ∀ L ∈ pool B S (a::A), B.good L

theorem ready_good (ha : Ready B S A) (hl : L ∈ pool B S A) : B.good L := by
  cases A with
  | nil => simp [pool] at hl; exact hl ▸ B.empty
  | cons => exact ha.2 _ hl

theorem extend_ready (hr : room B d) (ha : Ready B S A) (hl : A.length ≤ d) :
    ∃ a : V, Ready B S (a::A) := by
  let T := S.biUnion fun u => (pool B S A).image (move B u⁻¹)
  obtain ⟨a,he⟩ := hr T
  refine ⟨a,ha,fun L hL => ?_⟩
  obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp hL
  obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp h
  have hh : move B u⁻¹ J ∈ T := Finset.mem_biUnion.mpr
    ⟨u,hu,Finset.mem_image.mpr ⟨J,hJ,rfl⟩⟩
  have ht := he _ hh (B.transport _ (ready_good ha hJ) _)
    (by rwa [move_length,pool_length hJ])
  have hw := B.transport _ ht u
  change B.good (B.act u a :: move B u (move B u⁻¹ J)) at hw
  rwa [← move_mul,inv_mul_cancel,move_one] at hw

theorem find_ready (hr : room B d) (S : Finset G) (hp : p ≤ d+1) :
    ∃ A, A.length = p ∧ Ready B S A := by
  induction p with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ p ih =>
    obtain ⟨A,hA,h⟩ := ih (by omega)
    obtain ⟨a,ha⟩ := extend_ready hr h (by omega)
    exact ⟨a::A,by simp [hA],ha⟩

#print axioms pool_cons
#print axioms pool_length
#print axioms ready_good
#print axioms extend_ready
#print axioms find_ready

end WeightProof.Frame
