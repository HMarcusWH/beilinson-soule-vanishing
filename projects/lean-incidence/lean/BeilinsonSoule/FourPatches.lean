module

public import BeilinsonSoule.TetrahedronFlow

/-!
Comparison of four local primitives. Each pairwise difference is read
on the support of an edge. On a triple the three differences telescope.
Only the supplied domain of finite tensors is used in this argument.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Overlap

variable {V Y : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Y] [Module ℚ Y]

/-- In applications this is the subspace of finite-rank tensors. -/
structure Domain (V : Type*) [AddCommGroup V] [Module ℚ V] where
  allowed : Sub (Tensor V)
  closed : ∀ {x y : Tensor V}, x ∈ allowed → LinearMap.range y ≤ LinearMap.range x → y ∈ allowed

abbrev Gap (V Y : Type*) [AddCommGroup V] [Module ℚ V] [AddCommGroup Y] [Module ℚ Y] :=
  Tensor V →ₗ[ℚ] Y

def Compatible (F : Domain V) (A B C : Sub V) (i j k : Gap V Y) :=
  ∀ x ∈ F.allowed, Inside (A ⊓ B ⊓ C) x → i x - j x + k x = 0

theorem four (F : Domain V) {A B C D : Sub V} (h : A ⊓ B ⊓ C ⊓ D = ⊥)
    {x y z p q r : Tensor V}
    (fx : x ∈ F.allowed) (fy : y ∈ F.allowed) (fp : p ∈ F.allowed)
    (hx : Inside (A ⊓ B) x) (hy : Inside (A ⊓ C) y) (hz : Inside (A ⊓ D) z)
    (hp : Inside (B ⊓ C) p) (hq : Inside (B ⊓ D) q)
    (eA : x+y+z=0) (eB : -x+p+q=0) (eC : -y-p+r=0)
    (i j k l m n : Gap V Y)
    (abc : Compatible F A B C i j l) (abd : Compatible F A B D i k m)
    (acd : Compatible F A C D j k n) (bcd : Compatible F B C D l m n) :
    i x + j y + k z + l p + m q + n r = 0 := by
  obtain ⟨u,v,w,t,u1,v1,w1,t1,eu,ev,ew,et,eq,er,le⟩ :=
    tetra h hx hy hz hp hq eA eB eC
  have fu : u ∈ F.allowed := F.closed fx le
  have fv : v ∈ F.allowed := by
    rw [eu] at fx
    simpa using F.allowed.sub_mem fx fu
  have fw : w ∈ F.allowed := by
    rw [ev] at fy
    simpa using F.allowed.add_mem fu fy
  have ft : t ∈ F.allowed := by
    rw [et] at fp
    simpa using F.allowed.sub_mem fp fu
  rw [eu,ev,ew,et,eq,er]
  simp only [map_add,map_sub,map_neg]
  calc
    _ = (i u - j u + l u) + (i v - k v + m v) +
      (j w - k w + n w) + (l t - m t + n t) := by abel
    _ = 0 := by rw [abc u fu u1,abd v fv v1,acd w fw w1,bcd t ft t1]; simp

end BeilinsonSoule.Overlap
