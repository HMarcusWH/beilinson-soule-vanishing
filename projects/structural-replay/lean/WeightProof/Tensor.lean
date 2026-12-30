module

public import WeightProof.Block

@[expose] public section

noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat

namespace WeightProof.Integral

open Stable

variable {R : Type} [CommRing R] {d n m k : ℕ} {G : Type} [Group G]

/-!
On stabilizing a representation by one trivial summand the tensor
square acquires two copies of the original representation in the
stable primitive space. We verify this by partitioning matrix indices.
-/

def up (f : G →* SquareGL R n) : G →* SquareGL R (n+1) :=
  (SquareGL.pad R (Nat.le_succ _)).comp f

theorem up_LL (f : G →* SquareGL R n) (a : G) (i j : Fin n) :
    (up f a).val i.castSucc j.castSucc = (f a).val i j := by
  simp [up,SquareGL.pad_val,Mat.pad_entry]

theorem up_LR (f : G →* SquareGL R n) (a : G) (i : Fin n) :
    (up f a).val i.castSucc (Fin.last n) = 0 := by
  simp [up,SquareGL.pad_val,Mat.pad_entry]

theorem up_RL (f : G →* SquareGL R n) (a : G) (j : Fin n) :
    (up f a).val (Fin.last n) j.castSucc = 0 := by
  simp [up,SquareGL.pad_val,Mat.pad_entry,ne_of_gt (Fin.castSucc_lt_last j)]

theorem up_RR (f : G →* SquareGL R n) (a : G) :
    (up f a).val (Fin.last n) (Fin.last n) = 1 := by
  simp [up,SquareGL.pad_val,Mat.pad_entry]

def tens (f : G →* SquareGL R n) (g : G →* SquareGL R m) :
    G →* SquareGL R (n*m) := (PolyRep.kronGL R n m).comp (f.prod g)

theorem tens_entry (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (a : G) (i j : Fin n × Fin m) :
    (tens f g a).val (finProdFinEquiv i) (finProdFinEquiv j) =
    (f a).val i.1 j.1 * (g a).val i.2 j.2 := by
  simp [tens,PolyRep.kronGL,PolyRep.kron,Matrix.kroneckerMap_apply]

theorem tens_id (R : Type) [CommRing R] (n : ℕ) :
    tens (MonoidHom.id (SquareGL R n)) (MonoidHom.id (SquareGL R n)) =
      (PolyRep.tensor n).gl R :=
  MonoidHom.ext fun a => by
    rw [PolyRep.tensor, PolyRep.gl_prod, PolyRep.gl_std]
    rfl

theorem value_tens_swap (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (x : Prim G d) :
    value (tens f g) x = value (tens g f) x := by
  let e : Fin (n*m) ≃ Fin (m*n) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  apply value_equiv _ _ e
  intro a i j
  obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
  simp [e,tens_entry,mul_comm]

theorem value_tens_up (f : G →* SquareGL R n) (g : G →* SquareGL R m)
    (x : Prim G d) :
    value (tens (up f) g) x = value (tens f g) x + value g x := by
  let l : Fin (n*m) → Fin ((n+1)*m) := fun i =>
    finProdFinEquiv ((finProdFinEquiv.symm i).1.castSucc,(finProdFinEquiv.symm i).2)
  let r : Fin m → Fin ((n+1)*m) := fun j => finProdFinEquiv (Fin.last n,j)
  have hc (p : Fin n × Fin m) : l (finProdFinEquiv p) = finProdFinEquiv (p.1.castSucc,p.2) := by
    simp only [l,Equiv.symm_apply_apply]
  apply value_split _ _ _ l r
  · intro i j
    obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j,v⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [hc,hc]
    simp
  · intro i j
    simp [r]
  · intro i j
    simp [l,r]
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    cases i using Fin.lastCases
    · exact Or.inr ⟨j,rfl⟩
    · rename_i i
      exact Or.inl ⟨finProdFinEquiv (i,j),hc (i,j)⟩
  · intro a i j
    obtain ⟨i,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨j,rfl⟩ := finProdFinEquiv.surjective j
    rw [hc,hc,tens_entry,tens_entry,up_LL]
  · intro a i j
    simp [l,r,tens_entry,up_LR]
  · intro a i j
    simp [l,r,tens_entry,up_RL]
  · intro a i j
    simp [r,tens_entry,up_RR]

theorem value_tens_both (f : G →* SquareGL R n) (x : Prim G d) :
    value (tens (up f) (up f)) x = value (tens f f) x + value f x + value f x := by
  rw [value_tens_up, value_tens_swap f (up f), value_tens_up,up,value_pad]

/-!
Separate the exterior-square coordinates containing the final basis
vector. The residual block is the original action and the top block
is the original exterior square.
-/

def low (i : WedgeIndex n) : WedgeIndex (n+1) :=
  ⟨(i.val.1.castSucc,i.val.2.castSucc),Fin.castSucc_lt_castSucc_iff.mpr i.prop⟩

def high (i : Fin n) : WedgeIndex (n+1) :=
  ⟨(i.castSucc,Fin.last n),Fin.castSucc_lt_last _⟩

theorem low_injective : Function.Injective (low (n:=n)) := by
  rintro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,k⟩
  simp [low]

theorem high_injective : Function.Injective (high (n:=n)) := by
  intro i j
  simp [high]

theorem low_ne_high (i : WedgeIndex n) (j : Fin n) : low i ≠ high j := by
  simp [low,high]

theorem split_indices (i : WedgeIndex (n+1)) :
    (∃ j, low j = i) ∨ ∃ j, high j = i := by
  rcases i with ⟨⟨a,b⟩,h⟩
  change a < b at h
  cases a using Fin.lastCases
  · exact False.elim ((not_lt_of_ge (Fin.le_last _)) h)
  · rename_i a
    cases b using Fin.lastCases
    · exact Or.inr ⟨a,rfl⟩
    · rename_i b
      exact Or.inl ⟨⟨(a,b),Fin.castSucc_lt_castSucc_iff.mp h⟩,rfl⟩

def exterior (f : G →* SquareGL R n) : G →* SquareGL R (wedgeRank n) :=
  ((PolyRep.operations R).wedge n).comp f

theorem exterior_entry (f : G →* SquareGL R n) (a : G) (i j : WedgeIndex n) :
    (exterior f a).val (wedgeEquiv n i) (wedgeEquiv n j) =
    (f a).val i.val.1 j.val.1 * (f a).val i.val.2 j.val.2 -
    (f a).val i.val.1 j.val.2 * (f a).val i.val.2 j.val.1 :=
  (PolyRep.operations R).wedge_entry (f a) i j

theorem value_exterior_up (f : G →* SquareGL R n) (x : Prim G d) :
    value (exterior (up f)) x = value (exterior f) x + value f x := by
  let l : Fin (wedgeRank n) → Fin (wedgeRank (n+1)) := fun i =>
    wedgeEquiv (n+1) (low ((wedgeEquiv n).symm i))
  let r : Fin n → Fin (wedgeRank (n+1)) := fun i => wedgeEquiv (n+1) (high i)
  apply value_split _ _ _ l r
  · exact (wedgeEquiv _).injective.comp (low_injective.comp (wedgeEquiv n).symm.injective)
  · exact (wedgeEquiv _).injective.comp high_injective
  · intro i j
    exact fun h => low_ne_high _ _ ((wedgeEquiv (n+1)).injective h)
  · intro k
    obtain ⟨i,rfl⟩ := (wedgeEquiv (n+1)).surjective k
    rcases split_indices i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl ⟨wedgeEquiv n j,by simp [l]⟩
    · exact Or.inr ⟨j,rfl⟩
  · intro a i j
    obtain ⟨i,rfl⟩ := (wedgeEquiv n).surjective i
    obtain ⟨j,rfl⟩ := (wedgeEquiv n).surjective j
    simp [l,exterior_entry,low,up_LL]
  · intro a i j
    simp [l,r,exterior_entry,low,high,up_LR]
  · intro a i j
    simp [l,r,exterior_entry,low,high,up_RL]
  · intro a i j
    simp [r,exterior_entry,high,up_LL,up_LR,up_RR]

/-!
Adams square in the stable primitive model over arbitrary commutative
rings. This removes the rational-algebra hypothesis from construction
of this operation. It does not import a spectral law in finite characteristic.
-/

theorem sq_test (f : G →* SquareGL R n) (x : Prim G d) :
    square n (pfwd d f x) =
    value (tens f f) x - (2 : ℚ) • value (exterior f) x := by
  have t : ((PolyRep.tensor n).gl R).comp f = tens f f := by
    rw [← tens_id]
    exact MonoidHom.ext fun _ => rfl
  simp only [square,test, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, pfwd_pfwd,t,value]
  rfl

theorem sq_up (f : G →* SquareGL R n) (x : Prim G d) :
    square (n+1) (pfwd d (up f) x) = square n (pfwd d f x) := by
  rw [sq_test,sq_test,value_tens_both,value_exterior_up,smul_add,two_smul ℚ (value f x),
    add_assoc,add_sub_add_right_eq_sub]

theorem sq_one (x : Stage R d n) :
    square (n+1) (pfwd d (SquareGL.pad R (Nat.le_succ n)) x) = square n x := by
  simpa only [up,MonoidHom.comp_id,pfwd_id] using sq_up (MonoidHom.id _) x

theorem sq_compat (h : n ≤ m) (x : Stage R d n) :
    square m (pfwd d (SquareGL.pad R h) x) = square n x := by
  induction h with
  | refl => rw [SquareGL.pad_refl,pfwd_id]
  | @step m h ih =>
      rw [← SquareGL.pad_comp_pad h (Nat.le_succ m), ← pfwd_pfwd, sq_one, ih]

variable (R d)

theorem exists_square :
    ∃ f : K R d →ₗ[ℚ] K R d, ∀ n x, f (ι n x) = square n x :=
  lift _ (fun _ _ => sq_compat)

def psi : K R d →ₗ[ℚ] K R d := (exists_square R d).choose

theorem psi_ι (x : Stage R d n) :
    psi R d (ι n x) = square n x :=
  (exists_square R d).choose_spec n x

/-- Stable primitive K-theory with tensor and exterior-square
operations. The class maps are exactly the ones in the OAI model. -/
def object : RationalK R d where
  toOperations := PolyRep.operations R
  K := K R d
  cls n := ι n ∘ₗ pcl d
  cls_pad h β :=
    ⟨push_primitive (SquareGL.pad R h) β.prop, compat h (pcl d β)⟩
  kernel β := by
    rw [LinearMap.comp_apply, ker]
    simp only [pfwd_pcl, pcl_zero]
    rfl
  cover r x := by
    obtain ⟨n,hn,y,rfl⟩ := cover r x
    obtain ⟨z,rfl⟩ := pcl_surj d y
    exact ⟨n,hn,z,rfl⟩
  ψ := psi R d
  ψ_cls β :=
    ⟨push_primitive _ β.prop, push_primitive _ β.prop, psi_ι R d (pcl d β)⟩


theorem psi_agrees [Algebra ℚ R] : psi R d = Stable.adams R d := by
  apply LinearMap.ext
  intro z
  obtain ⟨n,_,x,rfl⟩ := Stable.cover 0 z
  rw [psi_ι,Stable.adams_ι]

end WeightProof.Integral
