module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Stable.Model

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Integral

/-!
Matrix permutations and block sums in the stable primitive space.
Only commutative ring operations are needed. In particular no
semisimplicity assumption or division in the coefficient ring occurs.
-/

open Matrix Stable

variable {R : Type} [CommRing R] {d n m k : ℕ} {G : Type} [Group G]

def value (f : G →* SquareGL R n) (x : Prim G d) : K R d :=
  ι n (pfwd d f x)

theorem value_pad (h : n ≤ k) (f : G →* SquareGL R n) (x : Prim G d) :
    value ((SquareGL.pad R h).comp f) x = value f x := by
  rw [value, ← pfwd_pfwd, compat, value]

theorem value_id (x : Stage R d n) :
    value (MonoidHom.id (SquareGL R n)) x = ι n x := by
  rw [value, pfwd_id]

theorem value_equiv (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (e : Fin n ≃ Fin m) (h : ∀ a i j, (g a).val (e i) (e j) = (f a).val i j)
    (x : Prim G d) : value f x = value g x := by
  have t := Fintype.card_congr e
  rw [Fintype.card_fin,Fintype.card_fin] at t
  subst m
  let P := (1 : Mat R n).submatrix e.symm id
  let Q := (1 : Mat R n).submatrix id e.symm
  have hpq : P * Q = 1 := by
    ext i j
    simp [P,Q,mul_apply,one_apply]
  have hqp : Q * P = 1 := by
    simp [Q,P,submatrix_mul_equiv]
  let b : SquareGL R n := ⟨P,Q,hpq,hqp⟩
  have hb (a) : b * f a = g a * b := by
    apply Units.ext
    change P * (f a).val = (g a).val * P
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    simp [P,mul_apply,one_apply,h,Equiv.symm_apply_eq]
  exact congrArg (ι n) (Subtype.ext (DFunLike.congr_fun (fwd_conj _ _ b hb) x.val))

def join (f : G →* SquareGL R n) (g : G →* SquareGL R m) :
    G →* SquareGL R (n+m) := (SquareGL.block R n m).comp (f.prod g)

theorem join_LL (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (a : G) (i j : Fin n) :
    (join f g a).val (i.castAdd m) (j.castAdd m) = (f a).val i j := by
  exact Mat.block_LL ((f a).val,(g a).val) i j

theorem join_LR (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (a : G) (i : Fin n) (j : Fin m) :
    (join f g a).val (i.castAdd m) (j.natAdd n) = 0 := by
  exact Mat.block_LR ((f a).val,(g a).val) i j

theorem join_RL (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (a : G) (i : Fin m) (j : Fin n) :
    (join f g a).val (i.natAdd n) (j.castAdd m) = 0 := by
  exact Mat.block_RL ((f a).val,(g a).val) i j

theorem join_RR (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (a : G) (i j : Fin m) :
    (join f g a).val (i.natAdd n) (j.natAdd n) = (g a).val i j := by
  exact Mat.block_RR ((f a).val,(g a).val) i j

theorem value_swap (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (x : Prim G d) :
    value (join f g) x = value (join g f) x := by
  let e : Fin (n+m) ≃ Fin (m+n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  apply value_equiv _ _ e
  intro a i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [e,join_LL,join_LR,join_RL,join_RR]

theorem value_left (f : G →* SquareGL R n) (x : Prim G d) :
    value (join f (1 : G →* SquareGL R m)) x = value f x := by
  have he : join f (1 : G →* SquareGL R m) =
      (SquareGL.pad R (Nat.le_add_right n m)).comp f :=
    MonoidHom.ext fun a => (SquareGL.pad_add (f a) m).symm
  rw [he, value_pad]

theorem value_join (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (x : Prim G d) : value (join f g) x = value f x + value g x := by
  let p := (SquareGL.block R n m).comp (f.prodMap g)
  have he : join f g = p.comp (diag _) := MonoidHom.ext fun _ => rfl
  have hl : p.comp (MonoidHom.inl G G) = join f (1 : G →* SquareGL R m) :=
    MonoidHom.ext fun a => by simp [p,join]
  have hr : p.comp (MonoidHom.inr G G) = join (1 : G →* SquareGL R n) g :=
    MonoidHom.ext fun a => by simp [p,join]
  calc
    _ = value (join f (1 : G →* SquareGL R m)) x +
        value (join (1 : G →* SquareGL R n) g) x := by
      simp only [he,value,pfwd_pair,map_add,hl,hr]
    _ = _ := by rw [value_left, value_swap, value_left]


theorem value_split (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (u : G →* SquareGL R k)
    (l : Fin n → Fin k) (r : Fin m → Fin k)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (disj : ∀ i j, l i ≠ r j) (cov : ∀ i, (∃ j, l j = i) ∨ ∃ j, r j = i)
    (ll : ∀ a i j, (u a).val (l i) (l j) = (f a).val i j)
    (lr : ∀ a i j, (u a).val (l i) (r j) = 0)
    (rl : ∀ a i j, (u a).val (r i) (l j) = 0)
    (rr : ∀ a i j, (u a).val (r i) (r j) = (g a).val i j)
    (x : Prim G d) :
    value u x = value f x + value g x := by
  let t : Fin n ⊕ Fin m → Fin k := Sum.elim l r
  have bij : Function.Bijective t := by
    constructor
    · rintro (i|i) (j|j) e
      · exact congrArg Sum.inl (hl e)
      · exact False.elim (disj i j e)
      · exact False.elim (disj j i e.symm)
      · exact congrArg Sum.inr (hr e)
    · intro i
      rcases cov i with ⟨j,h⟩|⟨j,h⟩
      · exact ⟨Sum.inl j,h⟩
      · exact ⟨Sum.inr j,h⟩
  let e : Fin (n+m) ≃ Fin k := finSumFinEquiv.symm.trans (Equiv.ofBijective t bij)
  have he (i : Fin n) : e (i.castAdd m) = l i := by simp [e,t]
  have hs (i : Fin m) : e (i.natAdd n) = r i := by simp [e,t]
  rw [← value_join]
  symm
  apply value_equiv _ _ e
  intro a i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [he,hs,join_LL,join_LR,join_RL,join_RR,ll,lr,rl,rr]

end WeightProof.Integral
