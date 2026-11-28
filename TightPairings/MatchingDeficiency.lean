import TightPairings.Core

/-! # Interval matching deficiency -/

namespace TightPairings

variable {α : Type} {E : α → α → Prop}

/-- A matching on the given list with exactly the indicated number of uncovered positions. -/
inductive Pack (E : α → α → Prop) : List α → Nat → Prop
  | nil : Pack E [] 0
  | free {xs d} (x) : Pack E xs d → Pack E (x::xs) (d+1)
  | pair {xs d x y} : E x y → Pack E xs d → Pack E (x::y::xs) d
  | perm {xs ys d} : xs.Perm ys → Pack E xs d → Pack E ys d

private theorem allFree (xs : List α) : Pack E xs xs.length := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .free x ih

private theorem count {xs d} (h : Pack E xs d) : d≤xs.length ∧ d%2=xs.length%2 := by
  induction h with
  | nil => simp
  | free x h ih => simp only [List.length_cons]; omega
  | pair edge h ih => simp only [List.length_cons]; omega
  | perm p h ih => simpa [←p.length_eq] using ih

private theorem plusTwo {xs d} (h : Pack E xs d) (lt : d<xs.length) : Pack E xs (d+2) := by
  induction h with
  | nil => simp at lt
  | free x h ih => exact .free x (ih (by simpa using lt))
  | pair edge h ih => exact .free _ (.free _ h)
  | perm p h ih => exact .perm p (ih (by simpa [p.length_eq] using lt))

private theorem relax {xs d} (h : Pack E xs d) (k : Nat) (bd : d+2*k≤xs.length) :
    Pack E xs (d+2*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at bd ⊢
    have prev := ih (by omega)
    exact plusTwo prev (by omega)

private theorem append {xs ys d f} (h : Pack E xs d) (g : Pack E ys f) :
    Pack E (xs++ys) (d+f) := by
  induction h with
  | nil => simpa using g
  | free x h ih => simpa [Nat.succ_add] using Pack.free x ih
  | pair edge h ih => exact .pair edge ih
  | perm p h ih => exact .perm (p.append_right _) ih

private theorem normalize {xs d} (h : Pack E xs d) :
    ∃ u z, xs.Perm (u++z) ∧ u.length=d ∧ Pack E z 0 := by
  induction h with
  | nil => exact ⟨[],[],.nil,rfl,.nil⟩
  | free x h ih =>
    obtain ⟨u,z,p,e,mat⟩ := ih
    exact ⟨x::u,z,p.cons x,by simp [e],mat⟩
  | @pair xs d x y edge h ih =>
    obtain ⟨u,z,p,e,mat⟩ := ih
    refine ⟨u,x::y::z,?_,e,.pair edge mat⟩
    exact (((p.cons y).cons x).trans (List.perm_middle.symm.cons x)).trans List.perm_middle.symm
  | perm p h ih =>
    obtain ⟨u,z,t,e,mat⟩ := ih
    exact ⟨u,z,p.symm.trans t,e,mat⟩

private theorem cross (xs ys : List α) (edges : ∀ x∈xs, ∀ y∈ys, E x y) :
    Pack E (xs++ys) ((xs.length-ys.length)+(ys.length-xs.length)) := by
  induction xs generalizing ys with
  | nil => simpa using allFree (E:=E) ys
  | cons x xs ih =>
    cases ys with
    | nil => simpa using allFree (E:=E) (x::xs)
    | cons y ys =>
      have m := ih ys (by intro a ha b hb; exact edges a (by simp [ha]) b (by simp [hb]))
      have p := Pack.pair (edges x (by simp) y (by simp)) m
      apply Pack.perm (List.perm_middle.symm.cons x)
      simpa using p

private theorem joinAt {xs ys : List α} {a b} (p : Pack E xs a) (q : Pack E ys b)
    (edges : ∀ x∈xs, ∀ y∈ys, E x y) :
    Pack E (xs++ys) ((a-b)+(b-a)) := by
  obtain ⟨u,z,i,eu,h⟩ := normalize p
  obtain ⟨v,w,j,ev,g⟩ := normalize q
  have c := cross u v (by
    intro x hx y hy
    exact edges x (i.mem_iff.mpr (by simp [hx])) y (j.mem_iff.mpr (by simp [hy])))
  have out := append c (append h g)
  apply Pack.perm ((i.append j).symm.trans (.refl _)) 
  apply Pack.perm (by
    change ((u++v)++(z++w)).Perm ((u++z)++(v++w))
    simp only [List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _)
  simpa [eu,ev] using out

private theorem join_bound {xs ys : List α} {a b} (p : Pack E xs a) (q : Pack E ys b)
    (edges : ∀ x∈xs, ∀ y∈ys, E x y) :
    Pack E (xs++ys) (max (a-ys.length) (max (b-xs.length) ((xs.length+ys.length)%2))) := by
  have ac := count p
  have bc := count q
  let x := a+2*min ((xs.length-a)/2) ((b-a)/2)
  let y := b+2*min ((ys.length-b)/2) ((a-b)/2)
  have px : Pack E xs x := relax p _ (by omega)
  have py : Pack E ys y := relax q _ (by omega)
  have e : (x-y)+(y-x)=max (a-ys.length) (max (b-xs.length) ((xs.length+ys.length)%2)) := by
    by_cases le : a ≤ b
    · have ab : a-b=0 := by omega
      simp only [x,y,ab,Nat.zero_div,Nat.min_zero,Nat.mul_zero,Nat.add_zero]
      by_cases room : xs.length≤b <;> omega
    · have ba : b-a=0 := by omega
      simp only [x,y,ba,Nat.zero_div,Nat.min_zero,Nat.mul_zero,Nat.add_zero]
      by_cases room : ys.length≤a <;> omega
  rw [← e]
  exact joinAt px py edges

private theorem least {P : Nat → Prop} (n : Nat) (ok : P n) :
    ∃ d, P d ∧ ∀ k, P k → d≤k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j<n, P j
    · obtain ⟨j,hj,pg⟩ := smaller
      exact ih j hj pg
    · exact ⟨n,ok,fun k pk => by
        by_cases h : k<n
        · exact False.elim (smaller ⟨k,h,pk⟩)
        · omega⟩

noncomputable def deficit (E : α → α → Prop) (xs : List α) :=
  Classical.choose (least xs.length (allFree (E:=E) xs))
private theorem optimum (xs : List α) :
    Pack E xs (deficit E xs) ∧ ∀ k, Pack E xs k → deficit E xs≤k :=
  Classical.choose_spec (least xs.length (allFree (E:=E) xs))

-- Restrict an arbitrary matching to the two colour classes.
private theorem restrict (c : α → Bool) {xs d} (m : Pack E xs d) :
    ∃ l r, Pack E (xs.filter c) l ∧ Pack E (xs.filter (fun x => !(c x))) r ∧
    l≤d+(xs.filter (fun x => !(c x))).length ∧ r≤d+(xs.filter c).length ∧
    ((∀ x∈xs, ∀ y∈xs, E x y → c x=c y) → l+r=d) := by
  induction m with
  | nil => exact ⟨0,0,.nil,.nil,by simp,by simp,by simp⟩
  | @free xs d x h ih =>
    obtain ⟨l,r,lh,rh,ll,rr,sum⟩ := ih
    have sub (hom : ∀ a∈x::xs, ∀ b∈x::xs, E a b → c a=c b) :=
      sum (fun a ha b hb => hom a (by simp [ha]) b (by simp [hb]))
    cases q : c x <;> simp only [List.filter_cons,q,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;>
      first
      | exact ⟨l,r+1,lh,.free x rh,by omega,by omega,by intro h; have := sub h; omega⟩
      | exact ⟨l+1,r,.free x lh,rh,by omega,by omega,by intro h; have := sub h; omega⟩
  | @pair xs d x y ed h ih =>
    obtain ⟨l,r,lh,rh,ll,rr,sum⟩ := ih
    have sub (hom : ∀ a∈x::y::xs, ∀ b∈x::y::xs, E a b → c a=c b) :=
      sum (fun a ha b hb => hom a (by simp [ha]) b (by simp [hb]))
    have eq (hom : ∀ a∈x::y::xs, ∀ b∈x::y::xs, E a b → c a=c b) :=
      hom x (by simp) y (by simp) ed
    cases cx : c x <;> cases cy : c y <;> simp only [List.filter_cons,cx,cy,Bool.not_false,
      Bool.not_true,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;>
      first
      | exact ⟨l,r,lh,.pair ed rh,by omega,by omega,sub⟩
      | exact ⟨l,r,.pair ed lh,rh,by omega,by omega,sub⟩
      | exact ⟨l+1,r+1,.free x lh,.free y rh,by omega,by omega,by intro h; have := eq h; simp_all⟩
      | exact ⟨l+1,r+1,.free y lh,.free x rh,by omega,by omega,by intro h; have := eq h; simp_all⟩
  | perm p h ih =>
    obtain ⟨l,r,lh,rh,ll,rr,sum⟩ := ih
    have pl := p.filter c
    have pr := p.filter (fun x => !(c x))
    exact ⟨l,r,.perm pl lh,.perm pr rh,by simpa [←pr.length_eq] using ll,
      by simpa [←pl.length_eq] using rr,fun hom =>
        sum (fun a ha b hb => hom a (p.mem_iff.mp ha) b (p.mem_iff.mp hb))⟩

theorem exact_join (xs ys : List α) (c : α → Bool)
    (lc : ∀ x∈xs, c x=true) (rc : ∀ y∈ys, c y=false)
    (edges : ∀ x∈xs, ∀ y∈ys, E x y) :
    deficit E (xs++ys) = max (deficit E xs-ys.length)
      (max (deficit E ys-xs.length) ((xs.length+ys.length)%2)) := by
  have lp := optimum (E:=E) xs
  have rp := optimum (E:=E) ys
  have cp := optimum (E:=E) (xs++ys)
  have up := cp.2 _ (join_bound lp.1 rp.1 edges)
  obtain ⟨l,r,hl,hr,ll,rr,_⟩ := restrict c cp.1
  have fl : (xs++ys).filter c=xs := by
    rw [List.filter_append,List.filter_eq_self.mpr lc,List.filter_eq_nil_iff.mpr (by simpa using rc)]
    simp
  have fr : (xs++ys).filter (fun x => !(c x))=ys := by
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (by simpa using lc),
      List.filter_eq_self.mpr (by simpa using rc)]
    simp
  rw [fl] at hl rr
  rw [fr] at hr ll
  have := lp.2 _ hl
  have := rp.2 _ hr
  have par := (count cp.1).2
  rw [List.length_append] at par
  omega

theorem exact_union (xs ys : List α) (c : α → Bool)
    (lc : ∀ x∈xs, c x=true) (rc : ∀ y∈ys, c y=false)
    (hom : ∀ x∈xs++ys, ∀ y∈xs++ys, E x y → c x=c y) :
    deficit E (xs++ys)=deficit E xs+deficit E ys := by
  have lp := optimum (E:=E) xs
  have rp := optimum (E:=E) ys
  have cp := optimum (E:=E) (xs++ys)
  have up := cp.2 _ (append lp.1 rp.1)
  obtain ⟨l,r,hl,hr,_,_,eq⟩ := restrict c cp.1
  have := eq hom
  simp only [List.filter_append,List.filter_eq_self.mpr lc,
    List.filter_eq_nil_iff.mpr (by simpa using rc : ∀ x∈ys, ¬ c x=true),List.append_nil] at hl
  have fr : (xs++ys).filter (fun x => !(c x))=ys := by
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (by simpa using lc),
      List.filter_eq_self.mpr (by simpa using rc)]
    simp
  rw [fr] at hr
  have := lp.2 _ hl
  have := rp.2 _ hr
  omega

def orderRel (up : Bool) (x y : Int) : Prop := if up then x<y else y<x
def Edge (v : Nat → Int) (up : Bool) (i j : Nat) :=
  (i<j ∧ orderRel up (v i) (v j)) ∨ (j<i ∧ orderRel up (v j) (v i))
/-- The minimum number of uncovered positions in the specified interval and direction. -/
noncomputable def intervalDef (v : Nat → Int) (up : Bool) (s len : Nat) :=
  deficit (Edge v up) (List.range' s len)

theorem interval_facts (v : Nat → Int) (up : Bool) (s len : Nat) :
    intervalDef v up s len≤len ∧ intervalDef v up s len%2=len%2 := by
  simpa [intervalDef] using count (optimum (E:=Edge v up) (List.range' s len)).1

theorem interval_join {v : Nat → Int} {up s a b}
    (crossing : ∀ i, s≤i → i<s+a → ∀ j, s+a≤j → j<s+a+b → orderRel up (v i) (v j)) :
    intervalDef v up s (a+b)=max (intervalDef v up s a-b)
      (max (intervalDef v up (s+a) b-a) ((a+b)%2)) := by
  let c i := decide (i<s+a)
  have ex := exact_join (E:=Edge v up) (List.range' s a) (List.range' (s+a) b) c
    (by simp [c]) (by simp [c]; omega) (by
      simp only [List.mem_range'_1]
      intro i hi j hj
      exact .inl ⟨by omega,crossing i hi.1 hi.2 j hj.1 hj.2⟩)
  simpa [intervalDef] using ex

theorem interval_union {v : Nat → Int} {up s a b}
    (crossing : ∀ i, s≤i → i<s+a → ∀ j, s+a≤j → j<s+a+b → ¬orderRel up (v i) (v j)) :
    intervalDef v up s (a+b)=intervalDef v up s a+intervalDef v up (s+a) b := by
  let c i := decide (i<s+a)
  have ex := exact_union (E:=Edge v up) (List.range' s a) (List.range' (s+a) b) c
    (by simp [c]) (by simp [c]; omega) (by
      simp only [List.range'_append_1,List.mem_range'_1]
      intro i hi j hj edge
      rcases edge with ⟨lt,e⟩|⟨lt,e⟩ <;>
        by_cases l : i<s+a <;> by_cases t : j<s+a <;> simp_all [c] <;>
        first | omega | exact False.elim (crossing _ (by omega) (by omega) _ (by omega) (by omega) e))
  simpa [intervalDef] using ex

theorem erase_prefix_bound {v : Nat → Int} (up : Bool) (s a b : Nat) :
    intervalDef v up (s+a) b≤intervalDef v up s (a+b)+a := by
  let xs := List.range' s a
  let ys := List.range' (s+a) b
  let c i := decide (i<s+a)
  have lc : ∀ i∈xs, c i=true := by simp [c,xs]
  have rc : ∀ i∈ys, c i=false := by simp [c,ys]; omega
  have fl : (xs++ys).filter c=xs := by
    rw [List.filter_append,List.filter_eq_self.mpr lc,List.filter_eq_nil_iff.mpr (by simpa using rc)]
    simp
  have fr : (xs++ys).filter (fun i => !(c i))=ys := by
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (by simpa using lc),
      List.filter_eq_self.mpr (by simpa using rc)]
    simp
  obtain ⟨_,r,_,hr,_,rr,_⟩ := restrict c (optimum (E:=Edge v up) (xs++ys)).1
  rw [fr] at hr
  rw [fl] at rr
  have bd := Nat.le_trans ((optimum ys).2 r hr) rr
  simpa [intervalDef,xs,ys] using bd

theorem grow_prefix_bound {v : Nat → Int} (up : Bool) (s a b : Nat) :
    intervalDef v up s (a+b)≤a+intervalDef v up (s+a) b := by
  let xs := List.range' s a
  let ys := List.range' (s+a) b
  have h := append (allFree (E:=Edge v up) xs) (optimum (E:=Edge v up) ys).1
  simpa [intervalDef,xs,ys] using (optimum (xs++ys)).2 _ h

private theorem two_colors {R S : α → α → Prop} {xs : List α} (nd : xs.Nodup)
    (either : ∀ x∈xs, ∀ y∈xs, x≠y → R x y ∨ S x y) :
    ∃ a b, Pack R xs a ∧ Pack S xs b ∧ a+b≤xs.length+xs.length%2 := by
  match xs with
  | [] => exact ⟨0,0,.nil,.nil,by simp⟩
  | [x] => exact ⟨1,1,.free x .nil,.free x .nil,by simp⟩
  | x::y::zs =>
    have q := (List.nodup_cons.mp nd)
    have xy : x≠y := by intro h; subst y; exact q.1 (by simp)
    obtain ⟨a,b,ha,hb,bd⟩ := two_colors (List.nodup_cons.mp q.2).2
      (fun u hu t ht => either u (by simp [hu]) t (by simp [ht]))
    cases either x (by simp) y (by simp) xy with
    | inl h => exact ⟨a,b+2,.pair h ha,.free x (.free y hb),by simp; omega⟩
    | inr h => exact ⟨a+2,b,.free x (.free y ha),.pair h hb,by simp; omega⟩

theorem interval_two_colors {v : Nat → Int} (s n : Nat)
    (inj : ∀ i∈List.range' s n, ∀ j∈List.range' s n, v i=v j → i=j) (up : Bool) :
    intervalDef v up s n + intervalDef v (!up) s n ≤ n+n%2 := by
  let xs := List.range' s n
  obtain ⟨a,b,ha,hb,bd⟩ := two_colors (R:=Edge v up) (S:=Edge v (!up))
    (List.nodup_range' (s:=s) (n:=n)) (by
      intro i hi j hj ne
      have val : v i≠v j := fun e => ne (inj i hi j hj e)
      cases up <;> simp only [Edge,orderRel,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] <;> omega)
  have lo := (optimum _).2 _ ha
  have hi := (optimum _).2 _ hb
  unfold intervalDef
  simp only [List.length_range'] at bd
  omega

private theorem perfectMate {xs : List α} {d} (h : Pack E xs d) (zero : d=0) (nd : xs.Nodup)
    (sym : ∀ x y, E x y → E y x) :
    ∃ f : α → α, ∀ i∈xs, f i∈xs ∧ f (f i)=i ∧ E i (f i) := by
  classical
  induction h with
  | nil => exact ⟨id,by simp⟩
  | free x h ih => omega
  | @pair xs d x y e h ih =>
    have q := List.nodup_cons.mp nd
    have t := List.nodup_cons.mp q.2
    have xy : x≠y := by intro eq; subst y; exact q.1 (by simp)
    have nx : x∉xs := by intro hx; exact q.1 (by simp [hx])
    obtain ⟨g,ok⟩ := ih zero t.2
    let f i := if i=x then y else if i=y then x else g i
    refine ⟨f,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with hx|hy
    · subst i; simp [f,Ne.symm xy,e]
    · rcases List.mem_cons.mp hy with hy|hi
      · subst i; simp [f,xy,Ne.symm xy,sym x y e]
      · obtain ⟨mem,inv,edge⟩ := ok i hi
        have ix : i≠x := fun eq => nx (eq ▸ hi)
        have iy : i≠y := fun eq => t.1 (eq ▸ hi)
        have gx : g i≠x := fun eq => nx (eq ▸ mem)
        have gy : g i≠y := fun eq => t.1 (eq ▸ mem)
        simp [f,ix,iy,gx,gy,inv,edge,mem]
  | perm p h ih =>
    obtain ⟨f,ok⟩ := ih zero (p.nodup_iff.mpr nd)
    exact ⟨f,fun i hi => by
      obtain ⟨mem,inv,e⟩ := ok i (p.mem_iff.mpr hi)
      exact ⟨p.mem_iff.mp mem,inv,e⟩⟩

theorem zero_deficiency_good {v : Nat → Int} {up : Bool} {s r : Nat}
    (zero : intervalDef v up s (2*r)=0) :
    IsGoodWindow (fun i : Fin (2*r) => v (s+i.val)) := by
  obtain ⟨f,ok⟩ := perfectMate (optimum (List.range' s (2*r))).1 zero
    (List.nodup_range') (fun i j h => Or.symm h)
  have loc (i : Fin (2*r)) := ok (s+i.val) (List.mem_range'_1.mpr (by have := i.isLt; omega))
  let m (i : Fin (2*r)) : Fin (2*r) := ⟨f (s+i.val)-s,by
    have := List.mem_range'_1.mp (loc i).1; omega⟩
  have atM (i : Fin (2*r)) : s+(m i).val=f (s+i.val) := by
    dsimp [m]; have := List.mem_range'_1.mp (loc i).1; omega
  have pair : PairInvolution (orderRel up) (fun i : Fin (2*r) => v (s+i.val)) := by
    refine ⟨m,fun i => ?_⟩
    have inv := (loc i).2.1
    have edge := (loc i).2.2
    rw [←atM] at edge
    refine ⟨?_,?_,?_⟩
    · apply Fin.ext
      have both := atM (m i)
      rw [atM i,inv] at both
      omega
    · intro e; rw [e] at edge
      rcases edge with ⟨h,_⟩|⟨h,_⟩ <;> omega
    · intro h
      change i.val<(m i).val at h
      rcases edge with ⟨_,h⟩|⟨lt,_⟩
      · exact h
      · omega
  rw [good_iff_pairInvolution]
  cases up
  · exact .inr pair
  · exact .inl pair

/-- Close an arbitrary perfect matching of the remaining positions by the missing pair.
    Avoidance rules out its tested orientation. -/
theorem excluded_edge_of_avoiding {r : Nat} {a : Fin (2*r) → Int}
    (bad : ¬ IsGoodWindow a) (up : Bool) (i j : Fin (2*r)) (ij : i<j)
    (rest : ∀ x : Fin (2*r), x≠i → x≠j → Fin (2*r))
    (closed : ∀ x hi hj, rest x hi hj≠i ∧ rest x hi hj≠j)
    (invol : ∀ x hi hj, rest (rest x hi hj) (closed x hi hj).1 (closed x hi hj).2=x)
    (fixed : ∀ x hi hj, rest x hi hj≠x)
    (edges : ∀ x hi hj, x<rest x hi hj →
       (if up then a x<a (rest x hi hj) else a (rest x hi hj)<a x)) :
    ¬ (if up then a i<a j else a j<a i) := by
  intro edge
  let mate (x : Fin (2*r)) := if hi : x=i then j else if hj : x=j then i else rest x hi hj
  let rel (x y : Int) : Prop := if up then x<y else y<x
  have inv : PairInvolution rel a := by
    refine ⟨mate,fun x => ?_⟩
    by_cases hi : x=i
    · subst x
      simp [mate,Ne.symm (Fin.ne_of_lt ij),rel,edge]
    by_cases hj : x=j
    · subst x
      simp [mate,hi,Ne.symm hi,show ¬ j<i from Fin.not_lt.mpr (Fin.le_of_lt ij)]
    · have hc := closed x hi hj
      simp [mate,hi,hj,hc.1,hc.2,invol,fixed,rel]
      exact edges x hi hj
  apply bad
  apply (good_iff_pairInvolution a).mpr
  cases up
  · exact Or.inr inv
  · exact Or.inl inv

#print axioms interval_join
#print axioms interval_union
#print axioms exact_join
#print axioms exact_union
#print axioms erase_prefix_bound
#print axioms grow_prefix_bound
#print axioms interval_two_colors
#print axioms zero_deficiency_good
#print axioms excluded_edge_of_avoiding
#print axioms interval_facts

end TightPairings
