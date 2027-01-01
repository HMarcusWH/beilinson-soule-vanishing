import PolarProject

/-!
Extending the character calculation from primitive inputs to the
primitive projection of full homology. We reuse Modular.graph_extension
and the characteristic-independent equality of homology maps.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Polar

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}

variable {k : ℕ}

theorem symbol_char {ρ : PolyRep n m} {σ : PolyRep n k}
    (h : ρ.char = σ.char) (x : Level F d n) :
    symbol (ρ.gl F) x = symbol (σ.gl F) x := by
  have hh := congrFun h 1
  rw [char_one,char_one,Nat.cast_inj] at hh
  subst k
  rw [symbol_apply,symbol_apply,Modular.fwd_char h d]

theorem symbol_sum (hd : 0 < d) (ρ : PolyRep n m) (σ : PolyRep n k) (x : Level F d n) :
    symbol ((ρ.sum σ).gl F) x = symbol (ρ.gl F) x + symbol (σ.gl F) x := by
  have he : (ρ.sum σ).gl F = join (ρ.gl F) (σ.gl F) := MonoidHom.ext fun g => gl_sum ρ σ g
  rw [he,symbol_join hd]

def Evaluates (x : Level F d n) (E : Fun n →ₗ[ℚ] K F d) :=
  ∀ {m}, ∀ ρ : PolyRep n m, E ρ.char = symbol (ρ.gl F) x

theorem evaluator (hd : 0 < d) (x : Level F d n) : ∃ E, Evaluates x E := by
  let S : Set (Fun n × K F d) := {u | ∃ m, ∃ ρ : PolyRep n m,
    u = (ρ.char,symbol (ρ.gl F) x)}
  have h₁ : S.Nonempty := ⟨_,n,std n,rfl⟩
  have h₂ : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S := by
    rintro _ ⟨_,ρ,rfl⟩ _ ⟨_,σ,rfl⟩
    exact ⟨_,ρ.sum σ,by rw [char_sum,symbol_sum hd];rfl⟩
  obtain ⟨E,hE⟩ := Modular.graph_extension S h₁ h₂ (by
    rintro _ ⟨_,ρ,rfl⟩ _ ⟨_,σ,rfl⟩ h
    exact symbol_char h x)
  exact ⟨E,fun ρ => hE _ ⟨_,ρ,rfl⟩⟩

def psiAt (F : Type) [Field F] (d n : ℕ) : Level F d n →ₗ[ℚ] K F d :=
  symbol ((tensor n).gl F) - (2 : ℚ) • symbol ((wedge n).gl F)

theorem psiAt_char {x : Level F d n} {E : Fun n →ₗ[ℚ] K F d} (h : Evaluates x E)
    (ρ : PolyRep n m) : E (sq n ρ.char) = psiAt F d m (fwd d (ρ.gl F) x) := by
  rw [sq_char,map_sub,map_smul,h _,h _,gl_comp,gl_comp,psiAt,LinearMap.sub_apply,
    LinearMap.smul_apply,symbol_comp,symbol_comp]

theorem psiAt_id {x : Level F d n} {E : Fun n →ₗ[ℚ] K F d} (h : Evaluates x E) :
    E (sq n (std n).char) = psiAt F d n x := by rw [psiAt_char h,gl_std,fwd_id]

theorem psiAt_const (hd : 0 < d) {x : Level F d n} {E : Fun n →ₗ[ℚ] K F d}
    (h : Evaluates x E) (m : ℕ) : E (sq n (PolyRep.const n m).char) = 0 := by
  rw [psiAt_char h,show (PolyRep.const n m).gl F = 1 from
    MonoidHom.ext fun g => gl_const g,fwd_one hd,LinearMap.zero_apply,map_zero]

theorem psiAt_pad (hd : 0 < d) (n m : ℕ) (u : n ≤ m) (x : Level F d n) :
    psiAt F d m (fwd d (SquareGL.pad F u) x) = psiAt F d n x := by
  obtain ⟨E,h⟩ := evaluator hd x
  have he : (PolyRep.pad u).char = (std n).char + (PolyRep.const n (m-n)).char := by
    funext g
    rw [char_pad,char_const,Pi.add_apply,Nat.cast_sub u]
    rfl
  rw [← gl_pad u,← psiAt_char h,he,map_add,map_add,psiAt_id h,psiAt_const hd h,add_zero]

theorem psiAt_double (hd : 0 < d) (x : Level F d n) :
    psiAt F d (n+n) (fwd d (twice F n) x) = (2 : ℚ) • psiAt F d n x := by
  obtain ⟨E,h⟩ := evaluator hd x
  have he : ((std n).sum (std n)).gl F = twice F n := MonoidHom.ext fun _ => rfl
  rw [← he,← psiAt_char h,char_sum,map_add,map_add,psiAt_id h,two_smul]

#print axioms symbol_char
#print axioms symbol_sum
#print axioms evaluator
#print axioms psiAt_char
#print axioms psiAt_id
#print axioms psiAt_const
#print axioms psiAt_pad
#print axioms psiAt_double

end WeightProof.Polar
