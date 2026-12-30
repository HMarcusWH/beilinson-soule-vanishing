module

public import Research.PencilDepth
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace BeilinsonSoule.Pencils

open Module LinearMap Submodule

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]


variable {K Q : Type*} [AddCommGroup K] [Module F K] [AddCommGroup Q] [Module F Q]
variable (H : V →ₗ[F] V) (L : K →ₗ[F] V) (D : V →ₗ[F] Q)

def graphPart : K × V →ₗ[F] V := L.comp (LinearMap.fst F K V) + H.comp (LinearMap.snd F K V)

def M₀ : K × V →ₗ[F] V × Q := (LinearMap.snd F K V).prod 0

def M₁ : K × V →ₗ[F] V × Q :=
  (graphPart H L).prod (D.comp (graphPart H L))

def aff (t : F) : K × V →ₗ[F] V × Q :=
  (1-t) • M₀ + t • M₁ H L D

def pencil (a : F) : K × V →ₗ[F] V × Q := M₁ H L D - a • M₀

def shift (a : F) : V →ₗ[F] V := H - a • LinearMap.id

theorem graph_apply (k : K) (u : V) :
    graphPart H L (k,u) = L k + H u := rfl

theorem left_apply (k : K) (u : V) : (M₀ (F:=F) (Q:=Q)) (k,u) = (u,0) := rfl

theorem right_apply (k : K) (u : V) :
    M₁ H L D (k,u) = (L k + H u,D (L k + H u)) := rfl

theorem aff_zero : aff H L D 0 = M₀ := by simp [aff]

theorem aff_one : aff H L D 1 = M₁ H L D := by simp [aff]

theorem pencil_apply (a : F) (k : K) (u : V) :
    pencil H L D a (k,u) = (L k + H u - a • u,D (L k + H u)) := by
  simp [pencil,left_apply,right_apply,Prod.smul_mk,Prod.mk_sub_mk]

theorem shift_apply (a : F) (u : V) : shift H a u = H u - a • u := rfl

theorem pencil_eq (a : F) : pencil H L D a = M₁ H L D - a • M₀ := rfl

theorem aff_eq (t : F) (ht : t ≠ 0) : aff H L D t = t • pencil H L D (1-t⁻¹) := by
  unfold aff pencil
  rw [smul_sub, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ ht, ← neg_sub t 1, add_comm]
  refine Eq.trans ?_ (sub_eq_add_neg (t • M₁ H L D) ((t-1) • M₀)).symm
  exact congrArg (fun z => t • M₁ H L D + z) (neg_smul (t-1) (M₀ (F:=F) (K:=K) (V:=V) (Q:=Q)))

theorem pencil_ker (a : F) (ha : a ≠ 0) (k : K) (w : V) :
    (k,-w) ∈ ker (pencil H L D a) ↔ H w = L k + a • w ∧ w ∈ ker D := by
  rw [mem_ker,pencil_apply,map_neg,smul_neg,Prod.mk_eq_zero,sub_neg_eq_add,← sub_eq_add_neg]
  constructor
  · rintro ⟨h,h'⟩
    have e : L k - H w = -(a • w) := eq_neg_of_add_eq_zero_left h
    have ef : H w = L k + a • w := by
      rw [sub_eq_iff_eq_add',← sub_eq_add_neg] at e
      exact (sub_eq_iff_eq_add.mp e.symm)
    refine ⟨ef,?_⟩
    rw [e,map_neg,map_smul,neg_eq_zero,smul_eq_zero] at h'
    exact mem_ker.mpr (h'.resolve_left ha)
  · rintro ⟨h,h'⟩
    rw [h,sub_add_eq_sub_sub,sub_self,zero_sub,neg_add_cancel,map_neg,map_smul,
      mem_ker.mp h',smul_zero,neg_zero]
    exact ⟨rfl,rfl⟩

end BeilinsonSoule.Pencils
