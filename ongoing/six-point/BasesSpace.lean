import BasesOrbit

/-!
Stable configurations of signed bases. Equality has a witness in a common finite rank.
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


structure Pack (F I : Type) [Field F] where
  dim : ℕ
  cols : I → Single F dim

def raised (x : Pack F I) (h : x.dim ≤ n) : I → Single F n :=
  SquareGL.pad F h ∘ x.cols

def Agrees (x y : Pack F I) := ∃ (n : ℕ) (h : x.dim ≤ n) (k : y.dim ≤ n),
  Related (signs F n) (raised x h) (raised y k)

variable {x y z : Pack F I}

theorem agrees_refl (x : Pack F I) : Agrees x x := ⟨_,le_rfl,le_rfl,related_self ..⟩

theorem agrees_symm (h : Agrees x y) : Agrees y x := by
  obtain ⟨n,h,k,e⟩ := h
  exact ⟨n,k,h,related_symm e⟩

theorem raised_twice (x : Pack F I) (a : x.dim ≤ n) (b : n ≤ m) :
    SquareGL.pad F b ∘ raised x a = raised x (a.trans b) := by
  exact congrArg (fun u : Single F x.dim →* Single F m => ⇑u ∘ x.cols)
    (SquareGL.pad_comp_pad a b)

theorem agree_more {a : x.dim ≤ n} {b : y.dim ≤ n}
    (e : Related (signs F n) (raised x a) (raised y b)) (u : n ≤ m) :
    Related (signs F m) (raised x (a.trans u)) (raised y (b.trans u)) := by
  have hh := related_map e (T := signs F m) (SquareGL.pad F u) (fun _ => signs_pad u)
  rwa [raised_twice,raised_twice] at hh

theorem agrees_trans (h : Agrees x y) (k : Agrees y z) : Agrees x z := by
  obtain ⟨m,a,b,e⟩ := h
  obtain ⟨n,c,d,f⟩ := k
  exact ⟨m+n,by omega,by omega,related_trans (agree_more e (Nat.le_add_right m n))
    (agree_more f (Nat.le_add_left n m))⟩

def same (F I : Type) [Field F] : Setoid (Pack F I) where
  r := Agrees
  iseqv := ⟨agrees_refl,agrees_symm,agrees_trans⟩

def Panel (F I : Type) [Field F] := Quotient (same F I)

def showAt (x : Pack F I) : Panel F I := Quotient.mk _ x

def row (x : I → Single F n) : Panel F I := showAt ⟨n,x⟩

theorem showAt_iff : showAt x = showAt y ↔ Agrees x y :=
  ⟨Quotient.exact (s := same F I),Quotient.sound (s := same F I)⟩

theorem panel_exists (v : Panel F I) : ∃ x : Pack F I, showAt x = v := Quotient.exists_rep v

theorem row_related {f g : I → Single F n} (e : Related (signs F n) f g) : row f = row g := by
  apply showAt_iff.mpr
  refine ⟨n,le_rfl,le_rfl,?_⟩
  exact related_map e (SquareGL.pad F le_rfl) (fun _ => signs_pad _)

theorem row_raise (x : Pack F I) (h : x.dim ≤ n) : row (raised x h) = showAt x := by
  apply showAt_iff.mpr
  refine ⟨n,le_rfl,h,?_⟩
  change Related (signs F n) (SquareGL.pad F le_rfl ∘ raised x h) (raised x h)
  rw [raised_twice]
  exact related_self ..

theorem row_pad (x : I → Single F n) (a : n ≤ m) :
    row (SquareGL.pad F a ∘ x) = row x := row_raise ⟨n,x⟩ a

#print axioms agrees_refl
#print axioms agrees_symm
#print axioms raised_twice
#print axioms agree_more
#print axioms agrees_trans
#print axioms showAt_iff
#print axioms panel_exists
#print axioms row_related
#print axioms row_raise
#print axioms row_pad

end WeightProof.Bases
