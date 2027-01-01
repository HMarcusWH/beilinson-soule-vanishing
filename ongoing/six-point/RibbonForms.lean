import CoinBar
import PolarBands

/-!
Linear operators on normalized cochains of a commutative monoid.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof WeightProof.Cone WeightProof.Modular WeightProof.Anchor
open scoped Classical

open WeightProof.Frame WeightProof.Shear

namespace WeightProof.Ribbon

variable {M N G H : Type} [CommMonoid M] [CommMonoid N] [CommGroup G] [CommGroup H]
    {p q d j : ℕ}

open WeightProof.LinearBar WeightProof.Polar


variable {f g : List M → ℚ} {K L : List M}

abbrev Maps (M : Type) := List M → ℚ

def Row (M : Type) [CommMonoid M] (p : ℕ) : Submodule ℚ (Maps M) where
  carrier := {f | Strict f p ∧ Clean f}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' {x y} hx hy :=
    ⟨fun L hl => by rw [Pi.add_apply,hx.1 _ hl,hy.1 _ hl,add_zero],
     fun L hl => by rw [Pi.add_apply,hx.2 _ hl,hy.2 _ hl,add_zero]⟩
  smul_mem' a x hx :=
    ⟨fun L hl => by rw [Pi.smul_apply,hx.1 _ hl,smul_zero],
     fun L hl => by rw [Pi.smul_apply,hx.2 _ hl,smul_zero]⟩

def draw (u : M →* N) : Maps N →ₗ[ℚ] Maps M where
  toFun f L := f (L.map u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem draw_row (u : M →* N) {h : Maps N} (hh : h ∈ Row N p) : draw u h ∈ Row M p :=
  ⟨fun _ hk => hh.1 _ (by simpa using hk),fun _ hk => hh.2 _ (by
    simpa using List.mem_map_of_mem (f := u) hk)⟩

theorem cob_sub (f g : Maps M) : cob (f-g) = cob f - cob g := by
  ext L
  cases L with
  | nil => exact (sub_self (0:ℚ)).symm
  | cons x L =>
    simp only [cob,Pi.sub_apply]
    change _ - rest (fun S => f S - g S) x L = _
    rw [rest_sub]
    abel

theorem cob_mul (a : ℚ) (f : Maps M) : cob (a • f) = a • cob f := by
  ext L
  cases L with
  | nil => exact (mul_zero a).symm
  | cons x L =>
    have he : a * rest f x L = rest (a • f) x L :=
      rest_map (AddMonoidHom.mulLeft a) f x L
    simp only [cob,Pi.smul_apply,smul_eq_mul,mul_sub,he]

def δ (M : Type) [CommMonoid M] : Maps M →ₗ[ℚ] Maps M where
  toFun := cob
  map_add' f g := by
    have hz : cob (0 : Maps M) = 0 := by
      simpa only [zero_smul] using (cob_mul 0 f)
    have h := cob_sub f (0-g)
    rw [cob_sub (0:Maps M) g,hz,zero_sub,zero_sub,sub_neg_eq_add,sub_neg_eq_add] at h
    exact h
  map_smul' a f := cob_mul a f

theorem delta_sq (f : Maps M) : δ M (δ M f) = 0 := cob_cob f
theorem delta_row (h : f ∈ Row M p) : δ M f ∈ Row M (p+1) :=
  ⟨cob_strict h.1,cob_clean h.2⟩

theorem delta_draw (u : M →* N) (f : Maps N) : δ M (draw u f) = draw u (δ N f) := by
  ext L
  cases L with
  | nil => rfl
  | cons x L =>
    change f (L.map u) - rest (fun K => f (K.map u)) x L = cob f ((x::L).map u)
    rw [List.map_cons,cob,rest_list]

#print axioms draw_row
#print axioms cob_sub
#print axioms cob_mul
#print axioms delta_sq
#print axioms delta_row
#print axioms delta_draw

end WeightProof.Ribbon
