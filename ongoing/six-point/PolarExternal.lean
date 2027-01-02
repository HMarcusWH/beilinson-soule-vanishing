import PolarTensor

/-!
External tensor products are insensitive to trivial summands in either
variable as soon as both inputs are in positive degrees.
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


open Grid

variable {l k t : ℕ}

def rawProduct (F : Type) [Field F] (e : p+q=d) (n m : ℕ) :
    Level F p n →ₗ[ℚ] Level F q m →ₗ[ℚ] K F d :=
  (LinearMap.llcomp ℚ _ _ _ (symbol (kronGL F n m))).comp (cross e)

theorem raw_apply (e : p+q=d) (x : Level F p n) (y : Level F q m) :
    rawProduct F e n m x y = symbol (kronGL F n m) (cross e x y) := rfl

theorem raw_natural (e : p+q=d) (f : G →* Single F n) (g : H →* Single F m)
    (x : Hom G p) (y : Hom H q) :
    rawProduct F e n m (fwd p f x) (fwd q g y) = bil (cross e x y)
      (f.comp (MonoidHom.fst G H)) (g.comp (MonoidHom.snd G H)) := by
  rw [raw_apply,← cross_fwd,symbol_comp]
  rfl

theorem raw_left_join (e : p+q=d) (hd : 0 < d) (f : G →* Single F n)
    (g : G →* Single F l) (x : Hom G p) (y : Level F q m) :
    rawProduct F e (n+l) m (fwd p (join f g) x) y =
      rawProduct F e n m (fwd p f x) y + rawProduct F e l m (fwd p g x) y := by
  have he {k : ℕ} (f : G →* Single F k) :
      rawProduct F e k m (fwd p f x) y =
        bil (cross e x y) (f.comp (MonoidHom.fst _ _)) (MonoidHom.snd G (Single F m)) := by
    simpa only [fwd_id,MonoidHom.id_comp] using raw_natural e f (MonoidHom.id _) x y
  rw [he _,he _,he _]
  exact bil_join hd _ (f.comp (MonoidHom.fst G (Single F m)))
    (g.comp (MonoidHom.fst G (Single F m))) _

theorem raw_right_join (e : p+q=d) (hd : 0 < d) (f : G →* Single F m)
    (g : G →* Single F l) (x : Level F p n) (y : Hom G q) :
    rawProduct F e n (m+l) x (fwd q (join f g) y) =
      rawProduct F e n m x (fwd q f y) + rawProduct F e n l x (fwd q g y) := by
  have he {k : ℕ} (f : G →* Single F k) :
      rawProduct F e n k x (fwd q f y) =
        bil (cross e x y) (MonoidHom.fst (Single F n) G) (f.comp (MonoidHom.snd _ _)) := by
    simpa only [fwd_id,MonoidHom.id_comp] using raw_natural e (MonoidHom.id _) f x y
  rw [he _,he _,he _]
  exact bil_join_right hd _ _ (f.comp (MonoidHom.snd (Single F n) G))
    (g.comp (MonoidHom.snd (Single F n) G))

theorem raw_pad_left (e : p+q=d) (hp : 0 < p) (u : n ≤ k)
    (x : Level F p n) (y : Level F q m) :
    rawProduct F e k m (fwd p (SquareGL.pad F u) x) y = rawProduct F e n m x y := by
  let f := MonoidHom.id (Single F n)
  have he := pad_join u f
  have h := raw_left_join e (by omega) f (1 : Single F n →* Single F (k-n)) x y
  rw [fwd_one hp,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,add_zero] at h
  have hk : n+(k-n) = k := by omega
  generalize k-n = t at he h hk
  subst k
  rw [show SquareGL.pad F u = (SquareGL.pad F u).comp f from rfl,perm_fwd he,h]
  simp [f,fwd_id]

theorem raw_pad_right (e : p+q=d) (hq : 0 < q) (u : m ≤ k)
    (x : Level F p n) (y : Level F q m) :
    rawProduct F e n k x (fwd q (SquareGL.pad F u) y) = rawProduct F e n m x y := by
  let f := MonoidHom.id (Single F m)
  have he := pad_join u f
  have h := raw_right_join e (by omega) f (1 : Single F m →* Single F (k-m)) x y
  rw [fwd_one hq,LinearMap.zero_apply,map_zero,add_zero] at h
  have hk : m+(k-m) = k := by omega
  generalize k-m = t at he h hk
  subst k
  rw [show SquareGL.pad F u = (SquareGL.pad F u).comp f from rfl,perm_fwd he,h]
  simp [f,fwd_id]

#print axioms raw_apply
#print axioms raw_natural
#print axioms raw_left_join
#print axioms raw_right_join
#print axioms raw_pad_left
#print axioms raw_pad_right

end WeightProof.Polar
