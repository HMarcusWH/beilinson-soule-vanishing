import TracePlateau

/-!
Independent matrices at each depth until stabilization.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.TraceWords

open Matrix WeightProof.Polar
variable {F G : Type} [Field F] [Group G] {d n m : ℕ}


open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]


open WeightProof.Grid Stable WeightProof.Integral

variable {q l : ℕ}


open PolyRep WeightProof.Constants WeightProof.Coefficients
open scoped Pointwise

variable [Algebra k F] {f : G →* Single F n} {g : G →* Single F m}

variable {S : Set G} {a b : ℕ}

theorem increasing (hn : 0 < n) (hs : S.Finite)
    (h : ¬ Level k f S a) : a+1 ≤ finrank k (space k f S a) := by
  induction a with
  | zero =>
    have : FiniteDimensional k (space k f S 0) :=
      (Submodule.fg_iff_finiteDimensional _).mp (finite_space k hs 0 f)
    let i : Fin n := ⟨0,hn⟩
    have hu : (f 1).val ≠ 0 := by
      intro he
      have hh := congrArg (fun A : Mat F n => A i i) he
      simp at hh
    have : Nontrivial (space k f S 0) :=
      ⟨⟨⟨_,member (one_ball S 0) (f := f)⟩,0,fun h => hu (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  | succ a ih =>
    have : FiniteDimensional k (space k f S (a+1)) :=
      (Submodule.fg_iff_finiteDimensional _).mp (finite_space k hs _ _)
    have h' : ¬ Level k f S a := by
      intro h'
      apply h
      apply Submodule.span_le.mpr
      rintro _ ⟨s,hs,rfl⟩
      rw [ball,pow_succ'] at hs
      obtain ⟨t,ht,u,hu,rfl⟩ := Set.mem_mul.mp hs
      change (f (t*u)).val ∈ space k f S (a+1)
      rw [map_mul,Units.val_mul]
      exact left ht (h' (member hu))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih h')
      (Submodule.finrank_lt_finrank_of_lt ⟨monotone (by omega),h'⟩))

theorem unbounded_growth (hn : 0 < n) (hs : S.Finite) (hg : Subgroup.closure S = ⊤)
    (h : ¬ Limited k f) (a : ℕ) : a+1 ≤ finrank k (space k f S a) :=
  increasing hn hs (fun he => h (limited hs hg he))

theorem stable (hn : 0 < n) (hs : S.Finite) : Level F f S (n*n-1) := by
  by_contra hb
  have hh := increasing hn hs hb
  have hx := Submodule.finrank_le (space F f S (n*n-1))
  rw [Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one] at hx
  have he : space F f S (n*n-1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one]
    omega
  exact hb (show space F f S (n*n-1+1) ≤ space F f S (n*n-1) by rw [he]; exact le_top)

#print axioms increasing
#print axioms unbounded_growth
#print axioms stable

end WeightProof.TraceWords
