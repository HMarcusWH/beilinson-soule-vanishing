import CoinList

/-!
The dual test for exactness of homogeneous cocycles.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.LinearBar

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}


variable {X Y : Type}

variable {A : Type} [Group A]

def lin (f : List X → ℚ) : Form X :=
  Finsupp.linearCombination ℚ (fun s => f (points s))

theorem lin_one (f : List X → ℚ) (s : Slat X) : lin f (one s) = f (points s) := by
  rw [lin,one,Finsupp.linearCombination_single,one_smul]

theorem lin_atom (f : List X → ℚ) (h : f [] = 0) (L : List X) : lin f (atom L) = f L := by
  cases L with
  | nil => exact (map_zero _).trans h.symm
  | cons x L =>
    obtain ⟨s,hs⟩ := as_atom x L
    rw [← hs,atom_points,lin_one]

theorem lin_closed {f : List X → ℚ} (h : f [] = 0) (hc : faces f = 0) (x : Chain X) :
    lin f (raw x) = 0 := by
  rw [expand x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul,map_smul,← atom_points s,atom_raw]
  have he : lin f (faces atom (points s)) = faces f (points s) := by
    exact (faces_map (lin f).toAddMonoidHom atom (points s)).trans
      (congrArg (fun u => faces u (points s)) (funext (lin_atom f h)))
  rw [he,hc]
  exact smul_zero _

theorem lin_global {f : List A → ℚ} (h : ∀ a L, f (L.map (· * a)) = f L) :
    Global (lin f) := by
  intro a x
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [shift,send_one,lin_one,lin_one,points_map]
  exact congrArg (x s • ·) (h a _)

theorem form_solve {f : Form A} (h : ∀ x ∈ Cycle A p, f x = 0) :
    ∃ g : Form A, ∀ x ∈ Graded A p, g (bd x) = f x := by
  let S : Set (Chain A × ℚ) := {u | ∃ x ∈ Graded A p, bd x = u.1 ∧ f x = u.2}
  have hz : (0 : Chain A × ℚ) ∈ S := ⟨0,(Graded A p).zero_mem,map_zero _,map_zero _⟩
  have hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro u ⟨x,hx,he,hf⟩ v ⟨y,hy,hu,hv⟩
    exact ⟨x+y,(Graded A p).add_mem hx hy,by rw [map_add,he,hu];rfl,
      by rw [map_add,hf,hv];rfl⟩
  have graph : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2 := by
    rintro u ⟨x,hx,he,hf⟩ v ⟨y,hy,hu,hv⟩ heq
    have hc : x-y ∈ Cycle A p :=
      ⟨(Graded A p).sub_mem hx hy,by change bd (x-y) = 0; rw [map_sub,he,hu,heq,sub_self]⟩
    exact sub_eq_zero.mp (by rw [← hf,← hv,← map_sub,h _ hc])
  obtain ⟨g,hg⟩ := graph_extension S ⟨0,hz⟩ hadd graph
  exact ⟨g,fun x hx => hg (_,_) ⟨x,hx,rfl,rfl⟩⟩

#print axioms lin_one
#print axioms lin_atom
#print axioms lin_closed
#print axioms lin_global
#print axioms form_solve

end WeightProof.LinearBar
