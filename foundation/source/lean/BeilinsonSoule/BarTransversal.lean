module

public import BeilinsonSoule.BarLine

/-!
Choose one transversal in the subgroup, then average the path on each line.
The matching along any two successive edges composes exactly.
-/

@[expose] public section

noncomputable section

namespace BeilinsonSoule.Bar

open Growth Line Finset Classical

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

structure Lines (S : Finset G) where
  g : G
  T : Finset G
  typeG : g = 1 ∨ Function.Injective (fun n : ℕ => g^n)
  loc : Local S T
  sep : Separate g T
  cover : ∀ a, InGroup S a → ∃ t ∈ T, Same g a t

omit [DecidableEq G] in
theorem same_unit {x y : G} (h : Same 1 x y) : x = y := by
  obtain ⟨i,j,e⟩ := h
  simpa using e

theorem lines_of_virtual (h : VirtuallyCyclic S) : Nonempty (Lines S) := by
  rcases h with ⟨i,bound⟩ | ⟨g,T,_,inj,loc,sep,cov⟩
  · exact ⟨⟨1, words S i, Or.inl rfl, ⟨i,Subset.rfl⟩,
      fun _ _ _ _ e => same_unit e, fun a ha => ⟨a,bound _ ha,0,0,rfl⟩⟩⟩
  · exact ⟨⟨g,T,Or.inr inj,loc,sep,cov⟩⟩

namespace Lines

variable (L : Lines S)

def link (x y : G) := if L.g = 1 then (0 : Chain G) else path L.g x y

theorem link_len {x y : G} (h : Same L.g x y) : Len 2 (L.link x y) := by
  rw [link]
  split
  · exact over_zero
  · exact path_len h

theorem link_d {x y : G} (h : Same L.g x y) : d (L.link x y) = b [y⁻¹] - b [x⁻¹] := by
  rw [link]
  split
  · next e =>
    rw [e] at h
    rw [same_unit h, sub_self, map_zero]
  · exact path_d h

theorem link_add {x y z : G} (h : Same L.g x y) (k : Same L.g y z) :
    L.link x y + L.link y z = L.link x z := by
  by_cases e : L.g = 1
  · simp [link,e]
  · simpa only [link, ite_eq_right e] using path_add (L.typeG.resolve_left e) h k

theorem link_trans {x y : G} (h : Same L.g x y) (a : G) :
    L.link (x*a⁻¹) (y*a⁻¹) = trans a (L.link x y) := by
  by_cases e : L.g = 1
  · simp [link,e]
  · simpa only [link, ite_eq_right e] using path_trans (L.typeG.resolve_left e) h a

theorem ne : L.T.Nonempty := by
  obtain ⟨t, h, _⟩ := L.cover 1 ⟨0, mem_singleton_self _⟩
  exact ⟨t,h⟩

def dest (u v r : G) := Classical.epsilon (fun s => s ∈ L.T ∧ Same L.g (r*(u⁻¹*v)) s)

theorem matched {u v r : G} (e : InGroup S (u⁻¹*v)) (a : r ∈ L.T) :
    L.dest u v r ∈ L.T ∧ Same L.g (r*u⁻¹) (L.dest u v r*v⁻¹) := by
  obtain ⟨i,h⟩ := e
  obtain ⟨j,l⟩ := L.loc
  have cov := L.cover (r*(u⁻¹*v)) ⟨j+i, concat (l a) h⟩
  have hit : L.dest u v r ∈ L.T ∧ Same L.g (r*(u⁻¹*v)) (L.dest u v r) :=
    Classical.epsilon_spec cov
  have m := same_right hit.2 v⁻¹
  rw [mul_assoc, mul_inv_cancel_right] at m
  exact ⟨hit.1, m⟩

theorem representative {u r s : G} (a : r ∈ L.T) (b' : s ∈ L.T)
    (h : Same L.g (r*u⁻¹) (s*u⁻¹)) : r = s := by
  have e := same_right h u
  rw [inv_mul_cancel_right, inv_mul_cancel_right] at e
  exact L.sep _ a _ b' e

theorem permute {u v : G} (e : InGroup S (u⁻¹*v)) (f : G → Chain G) :
    av L.T (fun r => f (L.dest u v r)) = av L.T f := by
  refine av_permute (fun _ a => (L.matched e a).1) ?_ f
  intro r hr s hs eq
  have m := (L.matched e hr).2
  rw [eq] at m
  exact L.representative hr hs (same_trans m (same_symm (L.matched e hs).2))

theorem compose {u v w r : G} (e : InGroup S (u⁻¹*v)) (f : InGroup S (v⁻¹*w))
    (h : InGroup S (u⁻¹*w)) (a : r ∈ L.T) :
    L.dest v w (L.dest u v r) = L.dest u w r := by
  obtain ⟨s,m⟩ := L.matched e a
  obtain ⟨t,n⟩ := L.matched f s
  obtain ⟨l,p⟩ := L.matched h a
  exact L.representative t l (same_trans (same_symm n) (same_trans (same_symm m) p))

def point (u : G) := av L.T (fun r => b [(r*u⁻¹)⁻¹])

def step (u v r : G) := L.link (r*u⁻¹) (L.dest u v r*v⁻¹)

def walk (u v : G) := av L.T (L.step u v)

theorem point_len (u : G) : Len 1 (L.point u) := av_len (fun _ _ => over_b rfl)

theorem point_d (u : G) : d (L.point u) = b [] := by
  rw [point, av_map]
  simp only [d_b, faces, map_zero, sub_zero]
  exact av_const L.ne _

theorem point_trans (a u : G) : L.point (a*u) = trans a (L.point u) := by
  rw [point, point, av_map]
  apply av_congr
  intro r _
  simp [trans_b, mul_assoc]

theorem walk_len {u v : G} (e : InGroup S (u⁻¹*v)) : Len 2 (L.walk u v) :=
  av_len (fun _ a => L.link_len (L.matched e a).2)

theorem walk_d {u v : G} (e : InGroup S (u⁻¹*v)) :
    d (L.walk u v) = L.point v - L.point u := by
  rw [walk, av_map, point, point]
  rw [← L.permute e (fun s => b [(s*v⁻¹)⁻¹]), ← av_sub]
  exact av_congr (fun _ a => L.link_d (L.matched e a).2)

theorem walk_add {u v w : G} (e : InGroup S (u⁻¹*v)) (f : InGroup S (v⁻¹*w))
    (h : InGroup S (u⁻¹*w)) :
    L.walk u v + L.walk v w = L.walk u w := by
  rw [walk, walk, walk, ← L.permute e (L.step v w), ← av_add]
  apply av_congr
  intro r a
  obtain ⟨s,m⟩ := L.matched e a
  have n := (L.matched f s).2
  have q := L.link_add m n
  rw [L.compose e f h a] at q
  unfold step
  rw [L.compose e f h a]
  exact q

theorem walk_trans {u v : G} (e : InGroup S (u⁻¹*v)) (a : G) :
    L.walk (a*u) (a*v) = trans a (L.walk u v) := by
  rw [walk, walk, av_map]
  apply av_congr
  intro r hr
  have eq : L.dest (a*u) (a*v) r = L.dest u v r := by
    simp [dest, mul_assoc]
  rw [step, step, eq, mul_inv_rev, mul_inv_rev, ← mul_assoc, ← mul_assoc]
  exact L.link_trans (L.matched e hr).2 _

/-- All frames used by one face may be averaged independently. -/
def mean (U : Finset G) := av U L.point

def arc (U V : Finset G) := av U (fun u => av V (L.walk u))

theorem mean_len (U : Finset G) : Len 1 (L.mean U) := av_len (fun _ _ => L.point_len _)

theorem mean_d {U : Finset G} (ne : U.Nonempty) : d (L.mean U) = b [] := by
  rw [mean, av_map]
  simp only [point_d]
  exact av_const ne _

theorem mean_trans (U : Finset G) (a : G) :
    L.mean (Overlap.move a U) = trans a (L.mean U) := by
  rw [mean, mean, av_map, Overlap.move, av_image (fun _ _ e => mul_left_cancel e)]
  exact av_congr (fun _ _ => L.point_trans _ _)

def Along (S U V : Finset G) := ∀ u ∈ U, ∀ v ∈ V, InGroup S (u⁻¹*v)

variable {U V W : Finset G}

theorem arc_len (e : Along S U V) : Len 2 (L.arc U V) :=
  av_len (fun _ a => av_len (fun _ b' => L.walk_len (e _ a _ b')))

theorem arc_d (e : Along S U V) (nu : U.Nonempty) (nv : V.Nonempty) :
    d (L.arc U V) = L.mean V - L.mean U := by
  rw [arc, av_map, mean, mean, ← av_const nu (av V L.point), ← av_sub]
  apply av_congr
  intro u a
  rw [av_map, ← av_const nv (L.point u), ← av_sub]
  exact av_congr (fun _ b' => L.walk_d (e _ a _ b'))

theorem arc_add (e : Along S U V) (f : Along S V W) (h : Along S U W)
    (nu : U.Nonempty) (nv : V.Nonempty) (nw : W.Nonempty) :
    L.arc U V + L.arc V W = L.arc U W :=
  av_path (p := L.walk) (q := L.walk) (r := L.walk) nu nv nw
    (fun _ a _ b' _ c => L.walk_add (e _ a _ b') (f _ b' _ c) (h _ a _ c))

theorem arc_trans (e : Along S U V) (a : G) :
    L.arc (Overlap.move a U) (Overlap.move a V) = trans a (L.arc U V) := by
  have inj : Function.Injective (a * ·) := fun _ _ h => mul_left_cancel h
  rw [arc, arc, av_map, Overlap.move, av_image inj]
  apply av_congr
  intro u x
  rw [av_map, Overlap.move, av_image inj]
  exact av_congr (fun _ y => L.walk_trans (e _ x _ y) _)

end Lines
end BeilinsonSoule.Bar
