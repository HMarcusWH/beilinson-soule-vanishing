module

public import Research.RawAssembly

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace BeilinsonSoule.Gluing


variable {E P : Type*}
variable (s t : E → P)

/-- Every nonempty finite collection of edges has an exposed endpoint. -/
def Leaf : Prop :=
  ∀ F : Finset E, F.Nonempty →
    ∃ e ∈ F, ∃ v, s e ≠ t e ∧ (s e = v ∨ t e = v) ∧
      ∀ a ∈ F, a ≠ e → s a ≠ v ∧ t a ≠ v

variable [DecidableEq P]
def column (e : E) (v : P) : ℚ :=
  (if t e = v then 1 else 0) - (if s e = v then 1 else 0)

theorem at_leaf (e : E) (v : P) (h : s e ≠ t e) (hp : s e = v ∨ t e = v) :
    column s t e v ≠ 0 := by
  rcases hp with rfl | rfl
  · simp [column,Ne.symm h]
  · simp [column,h]

theorem off_leaf (e : E) (v : P) (a : s e ≠ v) (b : t e ≠ v) :
    column s t e v = 0 := by simp [column,a,b]

theorem forest_zero (hf : Leaf s t) (F : Finset E) (m : E → ℚ)
    (h : ∀ v, ∑ e ∈ F, m e * column s t e v = 0) :
    ∀ e ∈ F, m e = 0 := by
  classical
  intro i hi
  by_contra hn
  let A := F.filter fun j => m j ≠ 0
  have ha : i ∈ A := Finset.mem_filter.mpr ⟨hi,hn⟩
  obtain ⟨e,he,v,ne,hit,far⟩ := hf A ⟨i,ha⟩
  obtain ⟨hep,hem⟩ := Finset.mem_filter.mp he
  have hh := h v
  rw [Finset.sum_eq_single_of_mem e hep] at hh
  · exact mul_ne_zero hem (at_leaf s t e v ne hit) hh
  · intro j hj hje
    by_cases hz : m j = 0
    · simp [hz]
    · have hJ : j ∈ A := Finset.mem_filter.mpr ⟨hj,hz⟩
      obtain ⟨a,b⟩ := far j hJ hje
      rw [off_leaf s t _ _ a b,mul_zero]

variable {L B C A : Type*}
variable [AddCommGroup L] [AddCommGroup B] [AddCommGroup C] [AddCommGroup A]

/-- Pull a diagonal correction back through one commutative square. -/
theorem zigzag_step (f : A →+ B) (h : A →+ L)
    (k : B →+ C) (g : L →+ C)
    (comm : ∀ a, k (f a)=g (h a)) (x : B)
    (r : L) (hr : k x=g r) (y : A) (hy : h y=r) :
    k (x-f y)=0 := by
  rw [map_sub,comm,hy,hr,sub_self]

theorem return_edge {P' : Type*} [AddCommGroup P']
    (f : A →+ B) (h : A →+ L)
    (k : B →+ C) (g : L →+ C)
    (comm : ∀ a, k (f a)=g (h a))
    (p : B →+ P') (elim : ∀ a, p (f a)=0)
    (x : B) (r : L) (hr : k x=g r) (y : A) (hy : h y=r) :
    ∃ v, k v=0 ∧ p v=p x := by
  exact ⟨x-f y,zigzag_step f h k g comm x r hr y hy,by rw [map_sub,elim,sub_zero]⟩

/-- The two columns of the tree, with a possible further map to the final quotient. -/
theorem tree_lift {E₂ V₂ V₅ Q : Type*}
    [AddCommGroup E₂] [AddCommGroup V₂] [AddCommGroup V₅] [AddCommGroup Q]
    (e₄ : A →+ L) (e₃ : L →+ E₂)
    (v₅ : V₅ →+ B) (v₄ : B →+ C) (v₃ : C →+ V₂)
    (h₄ : A →+ B) (h₃ : L →+ C) (h₂ : E₂ →+ V₂)
    (p : B →+ Q)
    (sq₄ : ∀ a, v₄ (h₄ a)=h₃ (e₄ a))
    (sq₃ : ∀ b, v₃ (h₃ b)=h₂ (e₃ b))
    (elim : ∀ a, p (h₄ a)=0) (inj : Function.Injective h₂)
    (dd : ∀ x, v₃ (v₄ x)=0)
    (east : ∀ r, e₃ r=0 → ∃ t, e₄ t=r)
    (west : ∀ v, v₄ v=0 → ∃ w, p (v₅ w)=p v)
    (x : B) (r : L) (lift : v₄ x=h₃ r) :
    ∃ w, p (v₅ w)=p x := by
  have hr : e₃ r=0 := by apply inj; rw [map_zero,← sq₃,← lift,dd]
  obtain ⟨y,hy⟩ := east r hr
  obtain ⟨v,hv,hp⟩ := return_edge h₄ e₄ v₄ h₃ sq₄ p elim x r lift y hy
  obtain ⟨w,hw⟩ := west v hv
  exact ⟨w,hw.trans hp⟩

end BeilinsonSoule.Gluing
