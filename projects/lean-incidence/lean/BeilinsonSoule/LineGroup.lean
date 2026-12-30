module

public import BeilinsonSoule.ProjectiveLine
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
Projectivities of the line as a permutation subgroup. Inversion and
the invertible affine maps give all nonsingular two by two matrices.
The point at infinity and each possible pole are included.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Farey

open scoped Classical

variable {F : Type} [Field F]

namespace Mob

def unity (F : Type) [Field F] : Mob F := ⟨1,0,0,1,by simp⟩

def prod (m n : Mob F) : Mob F :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d, by
    convert mul_ne_zero m.ok n.ok using 2
    ring⟩

def adj (m : Mob F) : Mob F := ⟨m.d,-m.b,-m.c,m.a,by
  convert m.ok using 2 <;> ring⟩

theorem unity_act (x : Option F) : (unity F).act x = x := by
  cases x <;> simp [unity,act,num,den,top,bot]

theorem prod_act (m n : Mob F) (x : Option F) :
    (prod m n).act x = m.act (n.act x) := by
  have C : (prod m n).num x = n.factor x * m.num (n.act x) := by
    conv_rhs => unfold num
    rw [ mul_add, mul_left_comm (n.factor x) m.a, mul_left_comm (n.factor x) m.b,
      (n.lift x).1, (n.lift x).2]
    simp only [num,den,prod]
    ring
  have D : (prod m n).den x = n.factor x * m.den (n.act x) := by
    conv_rhs => unfold den
    rw [ mul_add, mul_left_comm (n.factor x) m.c, mul_left_comm (n.factor x) m.d,
      (n.lift x).1, (n.lift x).2]
    simp only [num,den,prod]
    ring
  unfold act
  rw [C, D, mul_div_mul_left _ _ (n.factor_ne x)]
  simp [n.factor_ne]
  rfl

theorem adj_act (m : Mob F) (x : Option F) :
    m.adj.act (m.act x) = x := by
  have e : prod m.adj m = (⟨m.a*m.d-m.b*m.c,0,0,m.a*m.d-m.b*m.c,by
      simpa only [zero_mul,sub_zero] using mul_ne_zero m.ok m.ok⟩ : Mob F) := by
    simp [prod,adj]
    refine ⟨?_,?_,?_,?_⟩ <;> ring
  rw [← prod_act,e]
  cases x <;> simp [act,num,den,top,bot,m.ok]

theorem act_adj (m : Mob F) (x : Option F) :
    m.act (m.adj.act x) = x := by
  have h : m.adj.adj = m := by cases m; simp [adj]
  simpa only [h] using adj_act m.adj x

def perm (m : Mob F) : Equiv.Perm (Option F) :=
  ⟨m.act,m.adj.act,m.adj_act,m.act_adj⟩

def affine (a b : F) (h : a ≠ 0) : Mob F :=
  ⟨a,b,0,1,by simpa using h⟩

def reverse (F : Type) [Field F] : Mob F := ⟨0,1,1,0,by simp⟩

theorem aff_some (a b x : F) (h : a ≠ 0) :
    (affine a b h).act (some x) = some (a*x + b) := by
  simp [act,affine,num,den,top,bot]

theorem aff_none (a b : F) (h : a ≠ 0) : (affine a b h).act none = none := by
  simp [act,affine,den,top,bot]

theorem reverse_none : (reverse F).act none = some 0 := by
  simp [act,reverse,num,den,top,bot]

theorem reverse_some (x : F) : (reverse F).act (some x) =
    if x = 0 then none else some x⁻¹ := by
  simp [act,reverse,num,den,top,bot]

theorem reverse_twice (x : Option F) : (reverse F).act ((reverse F).act x) = x := by
  cases x with
  | none => rw [reverse_none,reverse_some,ite_eq_left rfl]
  | some x =>
    by_cases h : x=0
    · rw [reverse_some,ite_eq_left h,reverse_none,h]
    · rw [reverse_some,ite_eq_right h,reverse_some,ite_eq_right (inv_ne_zero h),inv_inv]

end Mob

open Mob

def affinePerms (F : Type) [Field F] : Set (Equiv.Perm (Option F)) :=
  {u | ∃ a b : F, ∃ h : a ≠ 0, (affine a b h).perm = u}

def projectivities (F : Type) [Field F] : Subgroup (Equiv.Perm (Option F)) :=
  Subgroup.closure (insert (Mob.reverse F).perm (affinePerms F))

def inversion (F : Type) [Field F] : projectivities F :=
  ⟨(Mob.reverse F).perm,Subgroup.subset_closure (Set.mem_insert _ _)⟩

def affines (F : Type) [Field F] : Set (projectivities F) :=
  (projectivities F).subtype ⁻¹' affinePerms F

theorem affine_fix (f : projectivities F) (hf : f ∈ affines F) :
    f • (none : Option F) = none := by
  obtain ⟨a,b,h,e⟩ := hf
  change (projectivities F).subtype f none = none
  rw [← e]
  exact aff_none _ _ _

theorem inversion_sq : inversion F * inversion F = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  exact Mob.reverse_twice

theorem generate : Subgroup.closure (insert (inversion F) (affines F)) = ⊤ := by
  have e : insert (inversion F) (affines F) =
      (projectivities F).subtype ⁻¹' (insert (Mob.reverse F).perm (affinePerms F)) := by
    ext x
    change x = inversion F ∨ _ ↔ x.val = (inversion F).val ∨ _
    rw [Subtype.val_inj]
    rfl
  rw [e]
  exact Subgroup.closure_preimage_eq_top _

theorem to_projectivities (m : Mob F) : m.perm ∈ projectivities F := by
  have h (u v : F) (hu : u ≠ 0) : (affine u v hu).perm ∈ projectivities F :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨u,v,hu,rfl⟩)
  by_cases c : m.c=0
  · have ad : m.a*m.d ≠ 0 := by simpa [c] using m.ok
    obtain ⟨an,dn⟩ := mul_ne_zero_iff.mp ad
    have e : m.perm = (affine (m.a/m.d) (m.b/m.d) (div_ne_zero an dn)).perm := by
      apply Equiv.ext
      intro x
      change m.act x = Mob.act (affine _ _ _) x
      cases x with
      | none => simp [Mob.act,affine,den,top,bot,c]
      | some x =>
        rw [aff_some]
        simp only [Mob.act,num,den,top,bot,c,zero_mul,mul_one,zero_add,ite_eq_right dn]
        congr 1
        ring
    rw [e]
    exact h _ _ _
  · let v := m.a/m.c
    let u := m.b-v*m.d
    have eq : v*m.c = m.a := div_mul_cancel₀ _ c
    have hn : u ≠ 0 := by
      intro hu
      have hb : m.b = v*m.d := sub_eq_zero.mp hu
      apply m.ok
      rw [hb,← eq]
      ring
    let f := affine u v hn
    let g := affine m.c m.d c
    have e : m = f.prod ((Mob.reverse F).prod g) := by
      have eb : u+v*m.d = m.b := sub_add_cancel _ _
      rcases m with ⟨a,b,c,d,ok⟩
      simp only [f,g,prod,Mob.reverse,affine,zero_mul,one_mul,mul_zero,
        mul_one,zero_add,add_zero]
      rw [Mob.mk.injEq]
      exact ⟨eq.symm, eb.symm, rfl, rfl⟩
    have ep : m.perm = f.perm * ((Mob.reverse F).perm * g.perm) := by
      apply Equiv.ext
      intro x
      change m.act x = f.act ((Mob.reverse F).act (g.act x))
      exact (congrArg (fun z : Mob F => z.act x) e).trans
        ((prod_act ..).trans (congrArg f.act (prod_act ..)))
    rw [ep]
    exact (projectivities F).mul_mem (h _ _ _) ((projectivities F).mul_mem
      (inversion F).prop (h _ _ _))

theorem from_projectivities (f : Equiv.Perm (Option F)) (hf : f ∈ projectivities F) :
    ∃ m : Mob F, m.perm = f := by
  induction hf using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨a,b,h,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  | one => exact ⟨unity F,Equiv.ext unity_act⟩
  | mul u v _ _ hu hv =>
    obtain ⟨m,rfl⟩ := hu
    obtain ⟨n,rfl⟩ := hv
    exact ⟨m.prod n,Equiv.ext (prod_act m n)⟩
  | inv u _ hu =>
    obtain ⟨m,rfl⟩ := hu
    exact ⟨m.adj,Equiv.ext fun _ => rfl⟩

end BeilinsonSoule.Farey
