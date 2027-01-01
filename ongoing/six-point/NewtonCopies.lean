import PolarFinite

/-!
Actions of any positive number of copies on the stable group.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat
open WeightProof
open scoped Classical

open PolyRep Stable WeightProof.Integral

namespace WeightProof.Newton

open WeightProof.Polar Grid

variable {G H I J P Q : Type} {d p q : ℕ}

variable [Group G] [Group H] {F : Type} [Field F] {r n m : ℕ}


variable {i j k w : ℕ}

def copies (f : G →* Single F n) : (j : ℕ) → G →* Single F (n*j)
  | 0 => 1
  | j+1 => join (copies f j) f

def repeatGL (F : Type) [Field F] (n j : ℕ) : Single F n →* Single F (n*j) :=
  copies (MonoidHom.id _) j

theorem join_along (f : H →* Single F n) (u : H →* Single F m) (g : G →* H) :
    (join f u).comp g = join (f.comp g) (u.comp g) := MonoidHom.ext fun _ => rfl

theorem copy_comp (f : H →* Single F n) (g : G →* H) (j : ℕ) :
    (copies f j).comp g = copies (f.comp g) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [copies,copies,join_along,ih]

theorem repeat_comp (f : G →* Single F n) (j : ℕ) :
    (repeatGL F n j).comp f = copies f j := copy_comp _ _ _

theorem copy_pad (f : G →* Single F n) (h : n ≤ m) (j : ℕ) :
    Permuted (copies ((SquareGL.pad F h).comp f) j)
      ((SquareGL.pad F (Nat.mul_le_mul_right j h)).comp (copies f j)) := by
  induction j with
  | zero =>
    apply perm_same
    exact MonoidHom.ext fun _ => (map_one (SquareGL.pad F _)).symm
  | succ j ih =>
    rw [copies,copies]
    exact perm_trans (perm_join ih (perm_refl _)) (join_pad (Nat.mul_le_mul_right j h) h _ _)

theorem copy_join (f : G →* Single F n) (g : G →* Single F m) (j : ℕ) :
    Permuted (copies (join f g) j) (join (copies f j) (copies g j)) := by
  induction j with
  | zero =>
    apply perm_same
    exact MonoidHom.ext fun _ => (map_one (SquareGL.block F 0 0)).symm
  | succ j ih =>
    rw [copies,copies,copies]
    exact perm_trans (perm_join ih (perm_refl _)) (perm_middle ..)

theorem copy_compat (j n m : ℕ) (u : n ≤ m) (x : Level F d n) :
    induced (repeatGL F m j) (fwd d (SquareGL.pad F u) x) =
      induced (repeatGL F n j) x := by
  rw [induced_comp,repeat_comp,← MonoidHom.comp_id (SquareGL.pad F u),
    perm_induced (copy_pad (MonoidHom.id _) u j),induced_pad]
  rfl

def amplify (F : Type) [Field F] (d j : ℕ) : Space F d →ₗ[ℚ] Space F d :=
  liftFull (fun n => induced (repeatGL F n j)) (copy_compat j)

theorem amplify_apply (j : ℕ) (x : Level F d n) :
    amplify F d j (put n x) = induced (repeatGL F n j) x :=
  liftFull_apply _ (copy_compat j) x

theorem amplify_induced (j : ℕ) (f : G →* Single F n) (x : Hom G d) :
    amplify F d j (induced f x) = induced (copies f j) x := by
  change amplify F d j (put n (fwd d f x)) = _
  rw [amplify_apply,induced_comp,repeat_comp]

theorem amplify_merge (e : p+q=d) (j : ℕ) (x : Space F p) (y : Space F q) :
    amplify F d j (merge F d (both F e x y)) =
      merge F d (both F e (amplify F p j x) (amplify F q j y)) := by
  obtain ⟨n,x,y,rfl,rfl⟩ := common x y
  rw [both_apply,merge_apply,amplify_apply,amplify_apply,amplify_apply]
  change induced (repeatGL F (n+n) j) (fwd d (SquareGL.block F n n) (cross e x y)) =
    merge F d (both F e (put (n*j) (fwd p (repeatGL F n j) x)) (put (n*j) (fwd q (repeatGL F n j) y)))
  rw [induced_comp,repeat_comp,both_apply,merge_apply,← cross_fwd,fwd_fwd]
  have h := copy_join (MonoidHom.fst (Single F n) (Single F n))
    (MonoidHom.snd (Single F n) (Single F n)) j
  change Permuted (copies (SquareGL.block F n n) j) _ at h
  rw [perm_induced h]
  have he := copy_comp (MonoidHom.id (Single F n)) (MonoidHom.fst (Single F n) (Single F n)) j
  have he' := copy_comp (MonoidHom.id (Single F n)) (MonoidHom.snd (Single F n) (Single F n)) j
  rw [MonoidHom.id_comp] at he he'
  rw [← he,← he']
  rfl

#print axioms join_along
#print axioms copy_comp
#print axioms repeat_comp
#print axioms copy_pad
#print axioms copy_join
#print axioms copy_compat
#print axioms amplify_apply
#print axioms amplify_induced
#print axioms amplify_merge

end WeightProof.Newton
