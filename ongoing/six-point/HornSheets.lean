import HornSelect
import AnchorTransport

/-!
Finite families of tuples with a different sheet permutation at each face.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Horn

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


open Stable WeightProof.Integral WeightProof.Bases

variable {M N : Type} [CommMonoid M] [CommMonoid N]


open WeightProof.ConfigK

def liftSheet (x : Fin (d+1) → G) : Chain G := atom (List.ofFn x)

omit [Group G] in
theorem lift_degree (x : Fin (d+1) → G) : liftSheet x ∈ Degree G d :=
  atom_degree (List.length_ofFn)

omit [Group G] in
theorem lift_bound (x : Fin (d+1) → G) : (liftSheet x).support.card ≤ 1 := by
  rw [liftSheet,List.ofFn_succ]
  obtain ⟨s,e⟩ := as_atom (x 0) (List.ofFn fun i : Fin d => x i.succ)
  rw [← e,atom_points]
  exact one_bound s

theorem lift_shift (x : Fin (d+1) → G) (a : G) :
    liftSheet (fun i => x i * a) = shift a (liftSheet x) := by
  unfold liftSheet shift
  rw [← atom_map,List.map_ofFn];rfl

theorem erase_points (x : Fin (d+2) → G) (i : Fin (d+2)) :
    (List.ofFn x).eraseIdx i.val = List.ofFn (x ∘ i.succAbove) := by
  have he := atFin_step (List.ofFn x) i
  rw [atFin_ofFn] at he
  rw [← he]
  exact (atFin_back (by rw [List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact i.isLt),List.length_ofFn]; rfl)).symm

theorem lift_raw (x : Fin (d+2) → G) :
    raw (liftSheet x) = ∑ i : Fin (d+2), (-1:ℚ)^i.val • liftSheet (x ∘ i.succAbove) := by
  apply by_functionals
  intro l
  have h : l (faces atom (List.ofFn x)) = faces (fun L => l (atom L)) (List.ofFn x) :=
    faces_map l.toAddMonoidHom atom (List.ofFn x)
  rw [liftSheet,atom_raw,h,indexed_faces _ _ List.length_ofFn,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [erase_points,map_smul];rfl

variable [Fintype I]

def sheets (x : I → Fin (d+1) → G) : Chain G := ∑ s, liftSheet (x s)

omit [Group G] in
theorem sheets_degree (x : I → Fin (d+1) → G) : sheets x ∈ Degree G d :=
  Submodule.sum_mem _ (fun _ _ => lift_degree _)

omit [Group G] in
theorem sheets_bound (x : I → Fin (d+1) → G) :
    (sheets x).support.card ≤ Fintype.card I := by
  simpa only [sheets,Finset.card_univ,mul_one] using sum_bound Finset.univ
    (fun s => liftSheet (x s)) 1 (fun _ _ => lift_bound _)

theorem sheets_raw (x : I → Fin (d+2) → G) :
    raw (sheets x) =
      ∑ i : Fin (d+2), (-1:ℚ)^i.val • sheets (fun s => x s ∘ i.succAbove) := by
  simp only [sheets,map_sum,lift_raw,Finset.smul_sum]
  rw [Finset.sum_comm]

#print axioms lift_degree
#print axioms lift_bound
#print axioms lift_shift
#print axioms erase_points
#print axioms lift_raw
#print axioms sheets_degree
#print axioms sheets_bound
#print axioms sheets_raw

end WeightProof.Horn
