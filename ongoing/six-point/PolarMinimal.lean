import FibreCover
import PolarBuild

/-!
A detected ordinary homology class admits a lift of minimum detecting
rank over all finite-kernel, finite-index covers. Further covers cannot
make this representation a combination of lower-rank representations.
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


open WeightProof.Fibre

variable {w k : ℕ} {S : Submodule ℚ (Weight F d w)} {x : Hom G d}

def Independent (f : G →* Single F n) : Prop :=
  ∀ (I : Type) [Group I] (φ : I →* G), Cover φ → ¬ Built I F n (f.comp φ)

def Possible (S : Submodule ℚ (Weight F d w)) (x : Hom G d) (k : ℕ) : Prop :=
  ∃ (H : Type) (_ : Group H) (φ : H →* G), Cover φ ∧
    ∃ (y : Hom H d) (g : H →* Single F k), fwd d φ y = x ∧ detect w g y ∉ S

theorem possible_self {f : G →* Single F n} (h : detect w f x ∉ S) : Possible S x n :=
  ⟨G,_,MonoidHom.id _,cover_id G,x,f,by rw [fwd_id],h⟩

theorem minimal_independent (hd : 0 < d) (hs : NoSplit F d w)
    (hmin : ∀ l, l < k → ¬ Possible S x l)
    {φ : H →* G} (hc : Cover φ) {y : Hom H d} (he : fwd d φ y = x)
    {f : H →* Single F k} (hn : detect w f y ∉ S) : Independent f := by
  intro I inst τ ht hb
  obtain ⟨z,hz⟩ := cover_surj ht d y
  apply hn
  rw [← hz,detect_comp]
  refine built_mem hd hs z ?_ hb
  intro l hl g
  by_contra hg
  exact hmin l hl ⟨I,inst,φ.comp τ,compose hc ht,z,g,by rw [← fwd_fwd,hz,he],hg⟩

theorem minimal_lift (hd : 0 < d) (hs : NoSplit F d w) {f : G →* Single F n}
    (hn : detect w f x ∉ S) :
    ∃ k, w ≤ k ∧ k ≤ n ∧ (∀ l, l < k → ¬ Possible S x l) ∧
    ∃ (H : Type) (_ : Group H) (φ : H →* G), Cover φ ∧
      ∃ (y : Hom H d) (g : H →* Single F k),
        fwd d φ y = x ∧ Independent g ∧ detect w g y ∉ S := by
  have hh : ∃ k, Possible S x k := ⟨n,possible_self hn⟩
  have hk : ∀ l, l < Nat.find hh → ¬ Possible S x l := fun _ h => Nat.find_min hh h
  obtain ⟨H,inst,φ,hc,y,g,he,hn'⟩ := Nat.find_spec hh
  refine ⟨Nat.find hh,?_,Nat.find_min' hh (possible_self hn),hk,
    H,inst,φ,hc,y,g,he,minimal_independent hd hs hk hc he hn',hn'⟩
  by_contra! h
  exact hn' (by rw [low_rank hd hs h];exact S.zero_mem)

theorem independent_self {f : G →* Single F n} (h : Independent f) :
    ¬ Built G F n f := by simpa only [MonoidHom.comp_id] using h G (MonoidHom.id _) (cover_id G)

theorem independent_cover {f : G →* Single F n} (h : Independent f)
    {φ : H →* G} (hc : Cover φ) : Independent (f.comp φ) := by
  intro I inst τ ht
  rw [MonoidHom.comp_assoc]
  exact h I _ (compose hc ht)

theorem independent_blocks {f : G →* Single F (n+m)} (h : Independent f)
    (hn : 0 < n) (hm : 0 < m) (b : Single F (n+m)) (g : G →* Single F (n+m))
    (he : ∀ a, b * f a = g a * b) : ¬ Preserves g := by
  intro hg
  exact independent_self h (.equivalent b he (.extension hg
    (.lower _ (by omega)) (.lower _ (by omega))))

theorem independent_tensor {f : G →* Single F (n*m)} (h : Independent f)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (b : Single F (n*m))
    (g : G →* Single F n) (u : G →* Single F m) :
    ¬ ∀ a, b * f a = tens g u a * b := by
  have h1 : n < n*m := by nlinarith
  have h2 : m < n*m := by nlinarith
  exact fun he => independent_self h (.equivalent b he (.tensor (.lower _ h1) (.lower _ h2)))

#print axioms possible_self
#print axioms minimal_independent
#print axioms minimal_lift
#print axioms independent_self
#print axioms independent_cover
#print axioms independent_blocks
#print axioms independent_tensor

end WeightProof.Polar
