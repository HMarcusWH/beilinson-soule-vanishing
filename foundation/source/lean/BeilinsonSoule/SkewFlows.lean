module

public import BeilinsonSoule.AngleCochain

/-!
The local linear algebra for gluing rational subfields of curves.
Skew tensors are evaluated as maps on the full algebraic dual.
The construction on a finite-rank input has image in the image of
that input and therefore stays finite rank.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Overlap

open Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

abbrev Sub (V : Type*) [AddCommGroup V] [Module ℚ V] := Submodule ℚ V
abbrev Form (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] ℚ
abbrev Tensor (V : Type*) [AddCommGroup V] [Module ℚ V] := Form V →ₗ[ℚ] V

structure Inside (A : Sub V) (x : Tensor V) : Prop where
  mem : ∀ φ, x φ ∈ A
  skew : ∀ φ ψ : Form V, φ (x ψ) = -ψ (x φ)

theorem Inside.neg {A : Sub V} {x : Tensor V} (h : Inside A x) : Inside A (-x) := by
  constructor
  · intro φ
    exact A.neg_mem (h.mem φ)
  · intro φ ψ
    simp only [LinearMap.neg_apply,map_neg,neg_neg,h.skew φ ψ]

theorem Inside.add {A : Sub V} {x y : Tensor V} (h : Inside A x) (g : Inside A y) :
    Inside A (x+y) := by
  constructor
  · intro φ
    exact A.add_mem (h.mem φ) (g.mem φ)
  · intro φ ψ
    simp only [LinearMap.add_apply,map_add,h.skew φ ψ,g.skew φ ψ,neg_add]

theorem Inside.mono {A B : Sub V} {x : Tensor V} (h : Inside A x) (e : A ≤ B) :
    Inside B x := ⟨fun φ => e (h.mem φ),h.skew⟩

theorem Inside.inf {A B : Sub V} {x : Tensor V} (h : Inside A x) (g : Inside B x) :
    Inside (A ⊓ B) x := ⟨fun φ => ⟨h.mem φ,g.mem φ⟩,h.skew⟩

theorem slices {A B C : Sub V} (h : A ⊓ B ⊓ C = ⊥) :
    ∃ a b c : V →ₗ[ℚ] V, (∀ v ∈ A, a v = 0) ∧ (∀ v ∈ B, b v = 0) ∧
      (∀ v ∈ C, c v = 0) ∧ ∀ v, a v + b v + c v = v := by
  let f := (A.mkQ.prod B.mkQ).prod C.mkQ
  have hf : LinearMap.ker f = ⊥ := by simp only [f,LinearMap.ker_prod,ker_mkQ,h]
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let a := g.comp ((A.mkQ.prod (0 : V →ₗ[ℚ] V ⧸ B)).prod (0 : V →ₗ[ℚ] V ⧸ C))
  let b := g.comp (((0 : V →ₗ[ℚ] V ⧸ A).prod B.mkQ).prod (0 : V →ₗ[ℚ] V ⧸ C))
  let c := g.comp (((0 : V →ₗ[ℚ] V ⧸ A).prod (0 : V →ₗ[ℚ] V ⧸ B)).prod C.mkQ)
  refine ⟨a,b,c,?_,?_,?_,?_⟩
  · intro v hv
    have e : A.mkQ v = 0 := (Quotient.mk_eq_zero A).mpr hv
    simp only [a,LinearMap.comp_apply,LinearMap.prod_apply,Function.prod,LinearMap.zero_apply,e]
    exact map_zero g
  · intro v hv
    have e : B.mkQ v = 0 := (Quotient.mk_eq_zero B).mpr hv
    simp only [b,LinearMap.comp_apply,LinearMap.prod_apply,Function.prod,LinearMap.zero_apply,e]
    exact map_zero g
  · intro v hv
    have e : C.mkQ v = 0 := (Quotient.mk_eq_zero C).mpr hv
    simp only [c,LinearMap.comp_apply,LinearMap.prod_apply,Function.prod,LinearMap.zero_apply,e]
    exact map_zero g
  · intro v
    have e : g (f v) = v := LinearMap.congr_fun hg v
    simp only [a,b,c,LinearMap.comp_apply,LinearMap.prod_apply,Function.prod,LinearMap.zero_apply,
      ← map_add,Prod.mk_add_mk,add_zero,zero_add]
    exact e

theorem Inside.annihilate {A : Sub V} {x : Tensor V} (hx : Inside A x)
    (φ : Form V) (e : ∀ v ∈ A, φ v = 0) : x φ = 0 := by
  by_contra h
  let f : ℚ →ₗ[ℚ] V := LinearMap.toSpanSingleton ℚ V (x φ)
  have k : LinearMap.ker f = ⊥ := by
    ext t
    simp [f,smul_eq_zero,h]
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f k
  have a : g (x φ) = 1 := by simpa [f] using LinearMap.congr_fun hg 1
  rw [hx.skew g φ,e _ (hx.mem g),neg_zero] at a
  exact zero_ne_one a

theorem split {A B C : Sub V} (h : A ⊓ B ⊓ C = ⊥)
    {x y z : Tensor V} (hx : Inside A x) (hy : Inside B y) (hz : Inside C z)
    (r : x + y + z = 0) :
    ∃ t : Tensor V, Inside (A ⊓ B) t ∧ Inside (A ⊓ C) (x-t) ∧
      Inside (B ⊓ C) (y+t) ∧ LinearMap.range t ≤ LinearMap.range x := by
  obtain ⟨a,b,c,ha,hb,hc,abc⟩ := slices h
  let t : Tensor V := x.comp c.dualMap
  have cx (φ : Form V) : x (a.dualMap φ) = 0 :=
    hx.annihilate _ fun v hv => by rw [LinearMap.dualMap_apply,ha v hv,map_zero]
  have cy (φ : Form V) : y (b.dualMap φ) = 0 :=
    hy.annihilate _ fun v hv => by rw [LinearMap.dualMap_apply,hb v hv,map_zero]
  have cz (φ : Form V) : z (c.dualMap φ) = 0 :=
    hz.annihilate _ fun v hv => by rw [LinearMap.dualMap_apply,hc v hv,map_zero]
  have sum (φ : Form V) : x φ + y φ + z φ = 0 := LinearMap.congr_fun r φ
  have dec (φ : Form V) : a.dualMap φ + b.dualMap φ + c.dualMap φ = φ := by
    ext v
    simp only [LinearMap.add_apply,LinearMap.dualMap_apply,← map_add,abc]
  have tm (φ : Form V) : t φ ∈ A ⊓ B := by
    refine ⟨hx.mem _,?_⟩
    have e := sum (c.dualMap φ)
    rw [cz,add_zero] at e
    change x (c.dualMap φ) ∈ B
    rw [eq_neg_of_add_eq_zero_left e]
    exact B.neg_mem (hy.mem _)
  have act (φ : Form V) : c (t φ) = t φ := by
    have e := abc (t φ)
    rwa [ha _ (tm φ).1,hb _ (tm φ).2,zero_add,zero_add] at e
  have skew (φ ψ : Form V) : φ (t ψ) = -ψ (t φ) := by
    calc
      _ = c.dualMap φ (x (c.dualMap ψ)) := congrArg φ (act ψ).symm
      _ = -c.dualMap ψ (x (c.dualMap φ)) := hx.skew ..
      _ = _ := congrArg Neg.neg (congrArg ψ (act φ))
  have ht : Inside (A ⊓ B) t := ⟨tm,skew⟩
  have hxt : Inside A (x-t) := by
    rw [sub_eq_add_neg]
    exact hx.add (ht.mono inf_le_left).neg
  have hyt : Inside B (y+t) := hy.add (ht.mono inf_le_right)
  have xm (φ : Form V) : (x-t) φ ∈ C := by
    have w : x (b.dualMap φ) + z (b.dualMap φ) = 0 := by
      simpa only [cy,add_zero] using sum (b.dualMap φ)
    have e : x φ = x (b.dualMap φ) + t φ := by
      conv => lhs; rw [← dec φ]
      rw [map_add,map_add,cx,zero_add]
      rfl
    rw [LinearMap.sub_apply,e,add_sub_cancel_right,eq_neg_of_add_eq_zero_left w]
    exact C.neg_mem (hz.mem _)
  refine ⟨t,ht,hxt.inf ⟨xm,hxt.skew⟩,hyt.inf ⟨?_,hyt.skew⟩,?_⟩
  · intro φ
    have k : (y+t) φ = -z φ - (x-t) φ := by
      have u : x φ + y φ = -z φ := eq_neg_of_add_eq_zero_left (sum φ)
      rw [← u,LinearMap.sub_apply,LinearMap.add_apply]
      abel
    rw [k]
    exact C.sub_mem (C.neg_mem (hz.mem φ)) (xm φ)
  · rintro _ ⟨φ,rfl⟩
    exact ⟨c.dualMap φ,rfl⟩

end BeilinsonSoule.Overlap
