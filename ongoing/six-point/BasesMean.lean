import BasesAverage

/-!
Averaging descends past independent changes of signed basis and a simultaneous right action.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Bases

open WeightProof.Grid WeightProof.Polar

variable {F G H J V W : Type} [Field F] [Group G] [Group H] [Group J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {p q d j n m : ℕ}

open Matrix WeightProof.Catalogue

variable {k l r s : ℕ} {I I' : Type}


open WeightProof.LinearBar WeightProof.Ribbon


variable {S : Subgroup G} [Fintype S] {h g : List G → ℚ}

def Indexed (S : Subgroup G) (f g : Fin n → G) := ∀ i, ∃ t ∈ S, f i = t * g i

theorem mix_map (S : Subgroup G) [Fintype S] (f : List G → ℚ) (K : List G) (a : G) :
    mix S f (K.map (· * a)) = mix S (fun L => f (L.map (· * a))) K := by
  induction K generalizing f with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,mix,mix]
    apply congrArg (meanAt S)
    ext t
    rw [ih]
    simp only [List.map_cons,mul_assoc]

theorem mix_indexed {x y : Fin n → G} (h : Indexed S x y) (f : List G → ℚ) :
    mix S f (List.ofFn x) = mix S f (List.ofFn y) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := h 0
    rw [List.ofFn_succ,List.ofFn_succ,mix,mix,he]
    rw [← mean_rotate (fun u : S => mix S (fun L => f (u.val*y 0::L))
      (List.ofFn (fun j => y j.succ))) (⟨t,ht⟩ : S)]
    apply congrArg (meanAt S)
    ext u
    rw [← mul_assoc]
    exact ih (x := fun j => x j.succ) (y := fun j => y j.succ) (fun i => h i.succ) _

theorem mix_fixed (S : Subgroup G) [Fintype S] (f : List G → ℚ) (x : Fin n → G)
    (c : ℚ) (h : ∀ y : Fin n → G, Indexed S y x → f (List.ofFn y) = c) :
    mix S f (List.ofFn x) = c := by
  induction n generalizing f with
  | zero => simpa [mix] using h x (fun i => ⟨1,S.one_mem,(one_mul _).symm⟩)
  | succ n ih =>
    rw [List.ofFn_succ,mix]
    refine Eq.trans ?_ (mean_const S c)
    apply congrArg (meanAt S)
    ext u
    apply ih
    intro y hy
    let z : Fin (n+1) → G := Fin.cons (α := fun _ => G) (u.val*x 0) y
    have hz : Indexed S z x := by
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨u,u.property,rfl⟩
      | succ i => simpa [z] using hy i
    simpa [List.ofFn_succ,z] using h z hz

theorem mix_related {x y : Fin n → G} (he : Related S x y) (f : List G → ℚ)
    (hi : ∀ a L, f (L.map (· * a)) = f L) :
    mix S f (List.ofFn x) = mix S f (List.ofFn y) := by
  obtain ⟨a,ha⟩ := he
  have hh : mix S f ((List.ofFn x).map (· * a)) = mix S f (List.ofFn x) := by
    rw [mix_map,funext (hi a)]
  rw [← hh,List.map_ofFn]
  exact mix_indexed (x := fun i => x i * a) ha _

#print axioms mix_map
#print axioms mix_indexed
#print axioms mix_fixed
#print axioms mix_related

end WeightProof.Bases
