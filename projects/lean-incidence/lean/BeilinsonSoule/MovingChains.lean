module

public import BeilinsonSoule.MovingFaces

/-!
Finite rational chains of ordered lists. Exactness here is before taking
coinvariants. The splitting uses a single vertex. All repeated words
are retained, so it also descends to alternating chains.
-/

@[expose] public section
noncomputable section

namespace BeilinsonSoule.Moving

abbrev Free (X : Type*) := X →₀ ℚ

variable {X Y V : Type*} [AddCommGroup V] [Module ℚ V]

def atom (x : X) : Free X := Finsupp.single x 1

def extend (f : X → V) : Free X →ₗ[ℚ] V := Finsupp.linearCombination ℚ f

@[simp] theorem eval_atom (f : X → V) (x : X) : extend f (atom x) = f x := by
  simp [extend,atom]

theorem checkAtoms {f g : Free X →ₗ[ℚ] V} (h : ∀ x, f (atom x) = g (atom x)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro x r
  have e : Finsupp.single x r = r • atom x := by simp [atom]
  rw [e,map_smul,map_smul,h]

def push (f : X → Y) : Free X →ₗ[ℚ] Free Y := extend (fun x => atom (f x))

@[simp] theorem push_atom (f : X → Y) (x : X) : push f (atom x) = atom (f x) :=
  eval_atom _ _

def D4 : Free (Four X) →ₗ[ℚ] Free (Three X) := extend (d4 atom)
def D5 : Free (Five X) →ₗ[ℚ] Free (Four X) := extend (d5 atom)
def D6 : Free (Six X) →ₗ[ℚ] Free (Five X) := extend (d6 atom)

def prepend4 (p : X) : Three X → Four X
  | (a,b,c) => (p,a,b,c)

theorem D4_D5 (z : Free (Five X)) : D4 (D5 z) = 0 := by
  have h : (D4.comp D5 : Free (Five X) →ₗ[ℚ] _) = 0 := by
    apply checkAtoms
    rintro ⟨⟨a,b,c,d⟩,e⟩
    simp only [LinearMap.comp_apply,D4,D5,eval_atom,d5,map_add,map_sub,LinearMap.zero_apply]
    exact dd4 atom ((a,b,c,d),e)
  exact DFunLike.congr_fun h z

theorem D5_D6 (z : Free (Six X)) : D5 (D6 z) = 0 := by
  have h : (D5.comp D6 : Free (Six X) →ₗ[ℚ] _) = 0 := by
    apply checkAtoms
    rintro ⟨⟨⟨a,b,c,d⟩,e⟩,g⟩
    simp only [LinearMap.comp_apply,D5,D6,eval_atom,d6,map_add,map_sub,LinearMap.zero_apply]
    exact dd5 atom (((a,b,c,d),e),g)
  exact DFunLike.congr_fun h z

theorem cone4 (p : X) (z : Free (Four X)) :
    D5 (push (prepend5 p) z) + push (prepend4 p) (D4 z) = z := by
  have h : D5.comp (push (prepend5 p)) + (push (prepend4 p)).comp D4 = LinearMap.id := by
    apply checkAtoms
    rintro ⟨a,b,c,d⟩
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,D5,D4,push_atom,
      eval_atom,d4,prepend4,prepend5,d5,map_sub,map_add]
    abel
  exact DFunLike.congr_fun h z

theorem cone5 (p : X) (z : Free (Five X)) :
    D6 (push (prepend6 p) z) + push (prepend5 p) (D5 z) = z := by
  have h : D6.comp (push (prepend6 p)) + (push (prepend5 p)).comp D5 = LinearMap.id := by
    apply checkAtoms
    rintro ⟨⟨a,b,c,d⟩,e⟩
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,D5,D6,push_atom,
      eval_atom,prepend6,prepend5,d6,d5,map_sub,map_add]
    abel
  exact DFunLike.congr_fun h z

theorem exact4 (p : X) (z : Free (Four X)) :
    D4 z = 0 ↔ ∃ w, D5 w = z := by
  constructor
  · intro h
    exact ⟨_,by simpa only [h,map_zero,add_zero] using cone4 p z⟩
  · rintro ⟨w,rfl⟩
    exact D4_D5 w

theorem exact5 (p : X) (z : Free (Five X)) :
    D5 z = 0 ↔ ∃ w, D6 w = z := by
  constructor
  · intro h
    exact ⟨_,by simpa only [h,map_zero,add_zero] using cone5 p z⟩
  · rintro ⟨w,rfl⟩
    exact D5_D6 w

end BeilinsonSoule.Moving
