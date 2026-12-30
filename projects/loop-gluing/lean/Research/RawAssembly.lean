module

public import Research.RawFaces
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.RawLift


open Finsupp

abbrev FourList (X : Type*) := X × X × X × X
abbrev FiveList (X : Type*) := X × X × X × X × X
abbrev Chain (X : Type*) := X →₀ ℚ

variable {X G A V : Type*} [AddCommGroup V] [Module ℚ V]
variable [AddCommGroup G] [AddCommGroup A] [Module ℚ A]

def faces : Chain (FiveList X) →ₗ[ℚ] Chain (FourList X) :=
  linearCombination ℚ (fun z =>
    pent (fun a b c d => single (a,b,c,d) (1:ℚ))
     z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

def test (f : X → X → X → X → V) : Chain (FourList X) →ₗ[ℚ] V :=
  linearCombination ℚ fun z => f z.1 z.2.1 z.2.2.1 z.2.2.2

def sumFive (f : X → X → X → X → V) : Chain (FiveList X) →ₗ[ℚ] V :=
  linearCombination ℚ fun z => pent f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem deletion_test (f : X → X → X → X → V) (z : Chain (FiveList X)) :
    sumFive f z = test f (faces z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y h g => simp only [map_add,h,g]
  | single p c =>
    rcases p with ⟨a,b,c',d,e⟩
    simp [sumFive,faces,pent,test,linearCombination_single]

theorem raw_cancellation (f : G → V) (w : X → X → G) (z : Chain (FiveList X))
    (h : faces z = 0) : sumFive (quad f w) z = 0 := by
  rw [deletion_test,h,map_zero]

variable {B : Type*} [AddCommGroup B] [Module ℚ B]
variable (π J : B →ₗ[ℚ] B) (e : B →ₗ[ℚ] A) (Γ N : B →ₗ[ℚ] V)
variable (r l q p : B)

def canonical := l + π r - π l - π q

theorem restore_endpoint (hr : e (π r) = e (π l) + e (π q)) :
    e (canonical π r l q) = e l := by
  unfold canonical
  rw [map_sub,map_sub,map_add,hr]
  abel

theorem restore_full (hπ : ∀ b, Γ (π b)=Γ b) (hr : Γ r=0) (hq : Γ q=0) :
    Γ (canonical π r l q) = 0 := by
  unfold canonical
  rw [map_sub,map_sub,map_add,hπ,hπ,hπ,hr,hq]
  abel

def split := l + J (π r - π l - π q) - (1/5:ℚ) • p

theorem split_endpoint (hJ : ∀ b, e b=0 → e (J b)=0)
    (hr : e (π r) = e (π l) + e (π q)) (hp : e p=0) :
    e (split π J r l q p) = e l := by
  have H : e (π r - π l - π q)=0 := by
    rw [map_sub,map_sub,hr]
    abel
  rw [split,map_sub,map_add,map_smul,hJ _ H,hp,smul_zero,add_zero,sub_zero]

theorem split_full (hπ : ∀ b, Γ (π b)=Γ b) (hJ : ∀ b, Γ (J b)=Γ b)
    (hr : Γ r=0) (hq : Γ q=0) (hp : Γ p=0) :
    Γ (split π J r l q p) = 0 := by
  rw [split,map_sub,map_add,map_smul,hJ,hp,smul_zero,sub_zero,
    map_sub,map_sub,hπ,hπ,hπ,hr,hq]
  abel

theorem split_cross (hπ : ∀ b, Γ (π b)=Γ b)
    (hJ : ∀ b, N (J b)=(3/5:ℚ) • Γ b)
    (hr : Γ r=0) (hq : Γ q=0) (hp : N p=(5:ℚ) • N l - (3:ℚ) • Γ l) :
    N (split π J r l q p) = 0 := by
  rw [split,map_sub,map_add,map_smul,hJ,hp,map_sub,map_sub,hπ,hπ,hπ,hr,hq]
  module

theorem split_simultaneous (hπ : ∀ b, Γ (π b)=Γ b)
    (hJ : ∀ b, N (J b)=(3/5:ℚ) • Γ b)
    (hG : ∀ b, Γ (J b)=Γ b)
    (hE : ∀ b, e b=0 → e (J b)=0)
    (he : e (π r) = e (π l) + e (π q)) (hr : Γ r=0) (hq : Γ q=0)
    (hp : N p=(5:ℚ) • N l - (3:ℚ) • Γ l) (hpG : Γ p=0) (hpE : e p=0) :
    ∃ b, e b=e l ∧ N b=0 ∧ (Γ-N) b=0 := by
  have h := split_cross π J Γ N r l q p hπ hJ hr hq hp
  exact ⟨_,split_endpoint π J e r l q p hE he hpE,h,by
    rw [LinearMap.sub_apply,split_full π J Γ r l q p hπ hG hr hq hpG,h,sub_self]⟩

end BeilinsonSoule.RawLift
