import PaintTest

/-!
Turn a scalar configuration cocycle into a natural row, extended by zero off the specified admissible lists.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

namespace WeightProof.Frame

variable {V G : Type} [Group G] {d p q n : ℕ}


variable {B : Design G V} {h g : Row G V} {L : List V} {f : Form G}

variable {S : Finset G} {A : List V} {a b : V} {z : Chain G}

open SixPoint SixPoint.SmallBudget SixPoint.Diagonal SixPoint.Degenerate

open WeightProof.Grid

variable {t : List V → ℚ} {μ : (V → ℚ) →ₗ[ℚ] ℚ}

def restrictList (B : Design G V) (p : ℕ) (t : List V → ℚ) (L : List V) :=
  if Full B p L then t L else 0

def restricted (B : Design G V) (p : ℕ) (t : List V → ℚ) : Row G V :=
  scalarRow G (restrictList B p t)

theorem restrict_at (hl : Full B p L) (t : List V → ℚ) :
    restricted B p t L = scalarRow G t L := by
  simp only [restricted,scalarRow,restrictList,ite_eq_left hl]

theorem restrict_natural (hi : ∀ L, Full B p L → ∀ u, t (move B u L) = t L) :
    Natural B (restricted B p t) := by
  intro u K x
  by_cases hk : Full B p K
  · rw [restrict_at (move_full B hk u),restrict_at hk]
    simp only [scalarRow,LinearMap.smul_apply,hi K hk u,shift,aug_send]
  have hk' : ¬Full B p (move B u K) := by
    intro ht
    have hh := move_full B ht u⁻¹
    rw [← move_mul,mul_inv_cancel,move_one] at hh
    exact hk hh
  simp [restricted,scalarRow,restrictList,hk,hk']

theorem scalar_faces (G : Type) (t : List V → ℚ) :
    faces (scalarRow G t) = scalarRow G (faces t) := by
  let T : ℚ →+ Form G := (LinearMap.id.smulRight ε : ℚ →ₗ[ℚ] Form G).toAddMonoidHom
  funext K
  exact (faces_map T t K).symm

theorem restrict_faces (hl : Full B (p+1) L) (t : List V → ℚ) :
    faces (restricted B p t) L = scalarRow G (faces t) L := by
  rw [← scalar_faces]
  exact faces_congr fun _ hK hk => restrict_at (sub_full hl hK hk) _

theorem restrict_flat (ht : Config B d t) : Flat B (d+1) (restricted B (d+1) t) := by
  intro K hk
  rw [restrict_faces hk,scalarRow,ht.closed K hk,zero_smul]

theorem scalar_up (G : Type) (t : List V → ℚ) : up (scalarRow G t) = 0 := by
  funext K
  apply LinearMap.ext
  intro x
  rw [up_apply,scalarRow,LinearMap.smul_apply,aug_raw,smul_zero]
  rfl

theorem read_coboundary (hz : z ∈ Cycle G d) (hd : 0 < d) (hw : Within S z)
    (hp : A.length = d) (ha : Ready B S (A ++ [b]))
    (hi : ∀ L, Full B d L → ∀ u, t (move B u L) = t L) :
    evaluate B b A (faces t) z = 0 := by
  have he : evaluate B b A (faces t) z = reading B b A (faces (restricted B d t)) z := by
    refine read_congr (q := 0) (by rw [hp,zero_add];exact graded_le hz.1) hw ?_
    intro K hk _ _ _
    rw [restrict_faces (show Full B (d+1) K from
      ⟨ready_good ha hk,by rw [pool_length hk,List.length_append,hp];rfl⟩)]
  cases A with
  | nil => simp at hp;omega
  | cons a A =>
    rw [he,read_boundary hz (restrict_natural hi),restricted,scalar_up,read_zero]

#print axioms restrict_at
#print axioms restrict_natural
#print axioms scalar_faces
#print axioms restrict_faces
#print axioms restrict_flat
#print axioms scalar_up
#print axioms read_coboundary

end WeightProof.Frame
