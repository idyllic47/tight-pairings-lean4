import TightPairings.Core
import TightPairings.IteratedBounds

namespace TightPairings

/-- Periodicity of strict comparisons that fit in one window. -/
def LocalPeriodic (r L : Nat) (a : Nat → Int) : Prop :=
  ∀ t (i j : Fin (2*r)), a (t+i.val) < a (t+j.val) ↔ a (t+L+i.val) < a (t+L+j.val)

/-- Phases in the same layer share a drift direction. -/
structure LayeredDrift (L : Nat) where
  layer : Fin L → Nat
  offset : Fin L → Int
  sign : Fin L → Bool
  sign_const : ∀ i j, layer i = layer j → sign i = sign j

def phase {L : Nat} (h : 0<L) (t : Int) : Fin L :=
  ⟨(t%L).toNat,by have := Int.emod_lt_of_pos t (show (0:Int)<L by omega); omega⟩

def height {L : Nat} (D : LayeredDrift L) (h : 0<L) (t : Int) :=
  D.offset (phase h t) + (if D.sign (phase h t) then (L:Int) else -(L:Int)) * (t/L)

def LayeredDrift.LayeredLt {L : Nat} (D : LayeredDrift L) (t u : Int) : Prop :=
  ∃ h : 0<L, D.layer (phase h t) < D.layer (phase h u) ∨
    (D.layer (phase h t) = D.layer (phase h u) ∧
      (height D h t < height D h u ∨ (height D h t = height D h u ∧ phase h t < phase h u)))

def oneLayerExample (t : Nat) : Int :=
  100 * (#[0, 5, 4, 3, 2, 7, 6, 1] : Array Int)[t % 8]! + t

private theorem check_lt {r} (a : Fin (2*r) → Int) :
    check (fun x y => decide (x < y)) r (List.ofFn a).reverse = true ↔ HasAscPairing a := by
  simpa [HasAscPairing] using check_correct (fun x y => decide (x < y)) r (List.ofFn a).reverse (by simp)

private theorem check_gt {r} (a : Fin (2*r) → Int) :
    check (fun x y => decide (x > y)) r (List.ofFn a).reverse = true ↔ HasDescPairing a := by
  simpa [HasDescPairing] using check_correct (fun x y => decide (x > y)) r (List.ofFn a).reverse (by simp)

theorem one_layer_no_asc_example :
    (∀ t, oneLayerExample t < oneLayerExample (t+8)) ∧
    (∀ s, ¬ HasAscPairing (r := 3) (fun i => oneLayerExample (s+i.val))) ∧
    (¬ HasDescPairing (r := 3) (fun i => oneLayerExample i.val)) ∧
    HasDescPairing (r := 3) (fun i => oneLayerExample (1+i.val)) := by
  refine ⟨fun t => by simp [oneLayerExample]; omega, ?_, ?_, ?_⟩
  · intro s h
    let p : Fin 8 := ⟨s%8,by omega⟩
    let v (i : Fin 6) := oneLayerExample (p.val+i.val)
    let c : Int := (s : Int) - p.val
    have shift (i : Fin 6) : oneLayerExample (s+i.val) = v i+c := by
      have eq : (s+i.val)%8 = (p.val+i.val)%8 := by dsimp [p]; omega
      simp only [v,oneLayerExample,eq,Int.natCast_add]
      dsimp [c]; omega
    have hf : ∀ q : Fin 8, check (fun x y => decide (x < y)) 3
        (List.ofFn (fun i : Fin 6 => oneLayerExample (q.val+i.val))).reverse = false := by decide +kernel
    have hc := (check_lt _).mpr h
    simp only [shift] at hc
    have e : List.ofFn (fun i => v i+c) = (List.ofFn v).map (·+c) := by
      apply List.ext_getElem <;> simp
    rw [e,← List.map_reverse,check_relabel (·+c) (fun x y => decide (x < y)) _ _ _ (by simp),hf p] at hc
    contradiction
  · rw [← check_gt]; decide +kernel
  · rw [← check_gt]; decide +kernel

/-- The odd slice in chronological order. -/
def oddSlice {n : Nat} (a : Fin n → Int) (r s : Nat) (hs : s+(2*r-1) ≤ n)
    (i : Fin (2*r-1)) := a ⟨s+i.val,by omega⟩

def ExposedAsc {n : Nat} (p : Fin n → Int) (j : Fin n) :=
  Cover (· < ·) ((List.ofFn p).reverse.eraseIdx (n-1-j.val))

def ExposedDesc {n : Nat} (p : Fin n → Int) (j : Fin n) :=
  Cover (· > ·) ((List.ofFn p).reverse.eraseIdx (n-1-j.val))

private theorem erase_slice {n m k s : Nat} (a : Fin n → Int) (hm : m=k+1)
    (hs : s+m ≤ n) (first : Bool) :
    let p (i : Fin m) := a ⟨s+i.val,by omega⟩
    let v (i : Fin k) := a ⟨s+(if first then 1 else 0)+i.val,by cases first <;> simp <;> omega⟩
    (List.ofFn p).reverse.eraseIdx (if first then k else 0) = (List.ofFn v).reverse := by
  dsimp only
  apply List.ext_getElem
  · cases first <;> simp [List.length_eraseIdx,hm]
  · intro i hi hj
    have ik : i<k := by simpa using hj
    cases first <;> simp [List.getElem_eraseIdx,ik,hm] <;> congr 2 <;> omega

theorem double_empty_run_reduces {r h : Nat} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (a : Fin (h+2*r-2) → Int) (inj : Function.Injective a)
    (empty : ∀ t (ht : t<h), let p := oddSlice a r t (by omega)
      (∀ j, ¬ ExposedAsc p j) ∧ (∀ j, ¬ ExposedDesc p j)) :
    IsAvoidingSeq (r-1) a := by
  refine ⟨inj,fun s hs good => ?_⟩
  let f := decide (s=h)
  let t := if f then s-1 else s
  have ht : t<h := by dsimp [t,f]; split <;> simp_all <;> omega
  let j : Fin (2*r-1) := ⟨if f then 0 else 2*r-2,by split <;> omega⟩
  have idx : 2*r-1-1-j.val = (if f then 2*(r-1) else 0) := by dsimp [j]; split <;> omega
  have align : t+(if f then 1 else 0)=s := by dsimp [t,f]; split <;> simp_all <;> omega
  have eq := erase_slice (m := 2*r-1) (k := 2*(r-1)) (s := t) a (by omega) (by omega) f
  dsimp only at eq
  simp only [align] at eq
  have emp := empty t ht
  rcases good with up | down
  · apply emp.1 j; unfold ExposedAsc; rw [idx]; exact eq.symm ▸ up
  · apply emp.2 j; unfold ExposedDesc; rw [idx]; exact eq.symm ▸ down


private theorem reverse_cover {R : Int → Int → Prop} {xs : List Int} (h : Cover R xs) :
    Cover (fun x y => R y x) xs.reverse := by
  let a (i : Fin xs.length) := xs[i.val]
  let b (i : Fin xs.length) := a i.rev
  have eq : List.ofFn b = xs.reverse := by apply List.ext_getElem <;> simp [b,a,Fin.rev,Nat.sub_sub,Nat.add_comm]
  have hc : Cover R (List.ofFn b).reverse := by simpa only [eq,List.reverse_reverse] using h
  obtain ⟨m,hm⟩ := (cover_iff_pairInvolution R b).mp hc
  have pair : PairInvolution (fun x y => R y x) a := by
    refine ⟨fun i => (m i.rev).rev, fun i => ⟨by simp [(hm _).1], ?_, ?_⟩⟩
    · intro e; exact (hm i.rev).2.1 (by simpa using congrArg Fin.rev e)
    · intro lt
      have e := (hm (m i.rev)).2.2 (show m i.rev < (m (m i.rev)) by
        rw [(hm _).1]; change i.val < xs.length-((m i.rev).val+1) at lt; change (m i.rev).val < xs.length-(i.val+1); omega)
      simpa only [b,(hm _).1,Fin.rev_rev] using e
  simpa only [a,List.ofFn_getElem] using (cover_iff_pairInvolution _ a).mpr pair

private theorem erase_flip (xs : List Int) (i : Fin xs.length) :
    (xs.reverse.eraseIdx (xs.length-1-i.val)).reverse = xs.eraseIdx i.val := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx]; omega
  · intro j hj hk
    have := i.isLt
    simp [List.length_eraseIdx] at hj hk
    simp only [List.getElem_reverse,List.getElem_eraseIdx,List.length_eraseIdx,List.length_reverse]
    split <;> split <;> (try simp only [List.getElem_reverse]) <;> split <;> (try simp only [List.getElem_reverse]) <;> congr 1 <;> omega

theorem internal_exposure_dichotomy {r : Nat} (hr : 1 ≤ r) (a : Fin (2*r+1) → Int)
    (av : IsAvoidingSeq r a) :
    let mid := oddSlice a r 1 (by omega)
    let left := a ⟨0,by omega⟩
    let right := a ⟨2*r,by omega⟩
    (∀ j, ExposedAsc mid j → right < mid j ∧ mid j < left) ∧
    (∀ j, ExposedDesc mid j → left < mid j ∧ mid j < right) ∧
    ((∀ j, ¬ ExposedAsc mid j) ∨ (∀ j, ¬ ExposedDesc mid j)) := by
  dsimp only
  let p := oddSlice a r 1 (by omega)
  let xs := List.ofFn p
  let l := a ⟨0,by omega⟩
  let z := a ⟨2*r,by omega⟩
  have head : (List.ofFn (window a r 0 (by omega))) = l :: xs := by
    apply List.ext_getElem
    · simp [xs]; omega
    · intro i hi hj; cases i <;> simp [xs,l,p,window,oddSlice,Nat.add_comm]
  have tail : (List.ofFn (window a r 1 (by omega))) = xs ++ [z] := by
    apply List.ext_getElem
    · simp [xs]; omega
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_append]
      split
      · simp [xs,p,window,oddSlice]
      · rename_i h; simp [xs] at h; simp at hi
        have : i=2*r-1 := by omega
        subst i; simp [xs,z,window]; congr 2; omega
  have pairs (R : Int → Int → Prop) (j : Fin (2*r-1))
      (e : Cover R (xs.reverse.eraseIdx (2*r-1-1-j.val))) :
      (R (p j) z → Cover R (List.ofFn (window a r 1 (by omega))).reverse) ∧
      (R l (p j) → Cover R (List.ofFn (window a r 0 (by omega))).reverse) := by
    let k : Fin xs.length := ⟨j.val,by simp [xs]⟩
    let q : Fin xs.reverse.length := ⟨2*r-1-1-j.val,by simp [xs]; omega⟩
    constructor
    · intro he; rw [tail]; simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
      apply Cover.pair q _ e
      have eqv : xs.reverse[q.val] = p j := by
        simp [xs,q]; congr 2; omega
      exact eqv ▸ he
    · intro he; rw [head]
      apply reverse_cover (R := fun x y => R y x)
      apply Cover.pair k _ ?_
      · simpa [xs,k] using he
      · have e' := reverse_cover e
        have eq := erase_flip xs k
        rw [← eq]; simpa only [xs,List.length_ofFn,k] using e'
  have strict (j : Fin (2*r-1)) : p j ≠ l ∧ p j ≠ z := by
    constructor <;> intro eq <;> have h := congrArg Fin.val (av.1 eq) <;>
      dsimp [p,l,z,oddSlice] at h <;> omega
  have up j (he : ExposedAsc p j) : z < p j ∧ p j < l := by
    have ⟨x,y⟩ := pairs (· < ·) j he
    have x' : ¬ p j < z := fun h => av.2 1 (by omega) (.inl (x h))
    have y' : ¬ l < p j := fun h => av.2 0 (by omega) (.inl (y h))
    have ⟨h₁,h₂⟩ := strict j
    omega
  have dn j (he : ExposedDesc p j) : l < p j ∧ p j < z := by
    have ⟨x,y⟩ := pairs (· > ·) j he
    have x' : ¬ z < p j := fun h => av.2 1 (by omega) (.inr (x h))
    have y' : ¬ p j < l := fun h => av.2 0 (by omega) (.inr (y h))
    have ⟨h₁,h₂⟩ := strict j
    omega
  refine ⟨up,dn,?_⟩
  by_cases hz : l < z
  · exact .inl (fun j he => by have := up j he; omega)
  · exact .inr (fun j he => by have := dn j he; omega)


private theorem erase_count {α} (c : α → Bool) (xs : List α) (i : Nat) (hi : i<xs.length) :
    (xs.eraseIdx i).countP c + (if c xs[i] then 1 else 0) = xs.countP c := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.countP_cons]
    | succ i => simp only [List.eraseIdx_cons_succ,List.countP_cons,List.getElem_cons_succ]
                have := ih i (by simpa using hi); omega

private theorem even_cover {α} (v : α → Int) (c : α → Bool) (R : Int → Int → Prop)
    (xs : List α) (chains : xs.Pairwise (fun x y => c x = c y → R (v y) (v x)))
    (size : xs.length % 2 = 0) (even : xs.countP c % 2 = 0) : Cover R (xs.map v) := by
  cases xs with
  | nil => exact .nil
  | cons x xs =>
    have pick : ∃ y ∈ xs, c y = c x := by
      apply Classical.byContradiction
      intro no
      have allDiff (y) (hy : y ∈ xs) : c y ≠ c x := fun e => no ⟨y,hy,e⟩
      cases hv : c x with
      | true =>
        have zero : xs.countP c = 0 := List.countP_eq_zero.mpr (fun y hy e => allDiff y hy (e.trans hv.symm))
        simp [hv,zero] at even
      | false =>
        have full : xs.countP c = xs.length := List.countP_eq_length.mpr (fun y hy => by have := allDiff y hy; cases e : c y <;> simp_all)
        simp [hv,full] at even
        simp at size; omega
    obtain ⟨y,hy,cy⟩ := pick
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    have pair := (List.pairwise_cons.mp chains).1 _ (List.getElem_mem hi) cy.symm
    apply Cover.pair (⟨i,by simpa⟩ : Fin (xs.map v).length) (by simpa using pair)
    have eq : (xs.map v).eraseIdx i = (xs.eraseIdx i).map v := by
      apply List.ext_getElem
      · simp [List.length_eraseIdx]
      · intro j h₁ h₂; simp [List.getElem_eraseIdx]; split <;> simp_all
    rw [eq]
    apply even_cover v c R _ ((List.pairwise_cons.mp chains).2.sublist (List.eraseIdx_sublist ..))
    · simp [List.length_eraseIdx,hi]; simp at size; omega
    · have := erase_count c xs i hi
      simp only [List.countP_cons] at even; rw [cy] at this
      split at this <;> simp_all <;> omega
termination_by xs.length
decreasing_by subst_vars; simp [List.length_eraseIdx,hi]; omega

/-- The odd middle has a color of odd multiplicity. Removing a point of that
color leaves two even chains. Either endpoint can complete the matching if
its comparison with the removed point has the required direction. -/
private theorem two_chain_window {r : Nat} (hr : 1 ≤ r) (a : Fin (2*r+1) → Int)
    (c : Fin (2*r+1) → Bool) (R : Int → Int → Prop)
    (splitEdge : ∀ x y z, R x z → R x y ∨ R y z)
    (chain : ∀ i j, i<j → c i=c j → R (a i) (a j)) :
    Cover R (List.ofFn (window a r 0 (by omega))).reverse ∨
    Cover R (List.ofFn (window a r 1 (by omega))).reverse := by
  let F := Fin (2*r+1)
  let l : F := ⟨0,by omega⟩
  let z : F := ⟨2*r,by omega⟩
  let xs : List F := List.ofFn (fun i : Fin (2*r-1) => ⟨1+i.val,by omega⟩)
  have len : xs.length = 2*r-1 := by simp [xs]
  have hc : xs.Pairwise (fun i j => c i=c j → R (a i) (a j)) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt; apply chain; simp [xs,Fin.lt_def]; omega
  let d := decide (xs.countP c % 2 = 1)
  have pick : ∃ y ∈ xs, c y = d := by
    apply Classical.byContradiction; intro no
    by_cases h : d = true
    · have eq : xs.countP c = 0 := List.countP_eq_zero.mpr (fun y hy e => no ⟨y,hy,e.trans h.symm⟩)
      simp [d,eq] at h
    · have eq : xs.countP c = xs.length := List.countP_eq_length.mpr (fun y hy => by cases e : c y; exact False.elim (no ⟨y,hy,by cases hd : d <;> simp_all⟩); rfl)
      simp [d,eq,len] at h; omega
  obtain ⟨y,hy,cy⟩ := pick
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  let ys := xs.eraseIdx i
  have rest : Cover (fun x y => R y x) (ys.map a) := by
    apply even_cover a c _ _ (hc.sublist (List.eraseIdx_sublist ..))
    · rw [List.length_eraseIdx,ite_eq_left hi,len]; omega
    · have e := erase_count c xs i hi
      rw [cy] at e
      change (xs.eraseIdx i).countP c % 2 = 0
      by_cases hd : xs.countP c % 2 = 1 <;> simp [d,hd] at e <;> omega
  have between : l < xs[i] ∧ xs[i] < z := by simp [F,l,z,xs,Fin.lt_def]; omega
  have edge : R (a l) (a xs[i]) ∨ R (a xs[i]) (a z) := by
    by_cases e : c l = c xs[i]
    · exact .inl (chain _ _ between.1 e)
    by_cases f : c xs[i] = c z
    · exact .inr (chain _ _ between.2 f)
    exact splitEdge _ _ _ (chain l z (by change 0<2*r; omega) (by grind))
  have eraseMap : (xs.map a).eraseIdx i = ys.map a := by
    apply List.ext_getElem
    · simp [ys,List.length_eraseIdx]
    · intro j hj hj'; simp [ys,List.getElem_eraseIdx]; split <;> simp_all
  rcases edge with e | e
  · left
    have eq : List.ofFn (window a r 0 (by omega)) = a l :: xs.map a := by
      apply List.ext_getElem
      · simp [len]; omega
      · intro j h₁ h₂; cases j <;> simp [window,xs,l,Nat.add_comm]
    rw [eq]; apply reverse_cover (R := fun x y => R y x)
    apply Cover.pair (⟨i,by simpa⟩ : Fin (xs.map a).length) (by simpa using e)
    rwa [eraseMap]
  · right
    have eq : List.ofFn (window a r 1 (by omega)) = xs.map a ++ [a z] := by
      apply List.ext_getElem
      · simp [len]; omega
      · intro j h₁ h₂
        simp only [List.getElem_append]; split
        · simp [xs,window]
        · rename_i hn; simp [len] at hn; simp at h₁
          have h : j=2*r-1 := by omega
          subst j; simp [window,len,z]; congr 2; omega
    rw [eq]; simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
    let k : Fin (xs.map a).length := ⟨i,by simpa⟩
    let q : Fin (xs.map a).reverse.length := ⟨xs.length-1-i,by simp; omega⟩
    apply Cover.pair q ?_ ?_
    · have he : (xs.map a).reverse[q.val] = a xs[i] := by simp [q]; congr 2; omega
      exact he ▸ e
    · have rev := reverse_cover rest
      have flip := congrArg List.reverse (erase_flip (xs.map a) k)
      simp only [List.reverse_reverse,List.length_map,k] at flip
      rw [← eraseMap,← flip] at rev
      exact rev

theorem two_increasing_chains_adjacent_good {r : Nat} (hr : 1 ≤ r)
    (a : Fin (2*r+1) → Int) (color : Fin (2*r+1) → Bool)
    (chain : ∀ i j, i<j → color i=color j → a i<a j) :
    HasAscPairing (window a r 0 (by omega)) ∨ HasAscPairing (window a r 1 (by omega)) :=
  two_chain_window hr a color (· < ·) (by intros; omega) chain

theorem two_decreasing_chains_adjacent_good {r : Nat} (hr : 1 ≤ r)
    (a : Fin (2*r+1) → Int) (color : Fin (2*r+1) → Bool)
    (chain : ∀ i j, i<j → color i=color j → a j<a i) :
    HasDescPairing (window a r 0 (by omega)) ∨ HasDescPairing (window a r 1 (by omega)) :=
  two_chain_window hr a color (· > ·) (by intros; omega) chain


theorem least_witness (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m, P m ∧ ∀ j, j<m → ¬ P j := by
  by_cases prev : ∃ k, k<n ∧ P k
  · obtain ⟨k,hk,hp⟩ := prev
    exact least_witness P k hp
  · exact ⟨n,h,fun j hj hp => prev ⟨j,hj,hp⟩⟩
termination_by n

private theorem high_pair (L : Nat) (a : Int → Int) (drift : ∀ t, a t < a (t+L)) :
    ∃ b : Int, (a b < a (b+1) ∧ a (b+2) < a (b+3)) ∨
      (a b < a (b+2) ∧ a (b+1) < a (b+3)) := by
  let T := max (a 0) (a 1) + 1
  have grow (t : Int) (k : Nat) : a t + k ≤ a (t+k*(L:Int)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := drift (t+k*(L:Int))
      simp only [Int.natCast_succ,Int.add_mul,Int.one_mul,← Int.add_assoc]; omega
  let k := (T - min (a 0) (a 1)).toNat
  let high (j : Nat) := T ≤ a (j:Int)
  let P (j : Nat) := high j ∧ high (j+1)
  have endHigh : P (k*L) := by
    have u := grow 0 k
    have v := grow 1 k
    dsimp [P,high]
    dsimp [k,T] at *; simp only [Int.zero_add] at u; rw [Int.add_comm 1] at v
    omega
  obtain ⟨m,hm,least⟩ := least_witness P _ endHigh
  have h₀ : ¬ high 0 := by simp [high,T]; omega
  have h₁ : ¬ high 1 := by simp [high,T]; omega
  obtain ⟨hm₀,hm₁⟩ := hm
  have two : 2 ≤ m := by
    by_cases h : m=0; subst m; contradiction
    by_cases h : m=1; subst m; contradiction
    omega
  have low : ¬ high (m-1) := fun h => least (m-1) (by omega) ⟨h,by simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hm₀⟩
  by_cases prev : high (m-2)
  · have three : 3 ≤ m := by
      by_cases eq : m=2; subst m; exact False.elim (h₀ prev)
      omega
    have low' : ¬ high (m-3) := fun h => least (m-3) (by omega) ⟨h,by rwa [show m-3+1=m-2 by omega]⟩
    refine ⟨(m:Int)-3,.inl ?_⟩
    dsimp [high] at *
    have e : ((m-3:Nat):Int) = (m:Int)-3 := by omega
    have f : ((m-2:Nat):Int) = (m:Int)-3+1 := by omega
    have g : ((m-1:Nat):Int) = (m:Int)-3+2 := by omega
    rw [e] at low'; rw [f] at prev; rw [g] at low
    rw [show (m:Int)-3+3=m by omega]; omega
  · refine ⟨(m:Int)-2,.inr ?_⟩
    dsimp [high] at *
    have f : ((m-2:Nat):Int) = (m:Int)-2 := by omega
    have g : ((m-1:Nat):Int) = (m:Int)-2+1 := by omega
    rw [f] at prev; rw [g] at low
    rw [show (m:Int)-2+2=m by omega,show (m:Int)-2+3=(m:Int)+1 by omega]; omega

private theorem shell_pairs {r L : Nat} (le : r ≤ L) (fit : L ≤ 2*r)
    (a : Int → Int) (drift : ∀ t, a t<a (t+L)) (b : Int)
    (core : PairInvolution (· < ·) (fun i : Fin (2*(L-r)) => a (b+i.val))) :
    ∃ s : Int, HasAscPairing (r := r) (fun i => a (s+i.val)) := by
  let w := 2*r-L
  let n := 2*(L-r)
  have cut : w+n=L := by dsimp [w,n]; omega
  obtain ⟨m,hm⟩ := core
  let mid (i : Fin (2*r)) (lo : w≤i.val) (hi : i.val<L) : Fin n := ⟨i.val-w,by omega⟩
  let mate (i : Fin (2*r)) : Fin (2*r) :=
    if lo : i.val<w then ⟨i.val+L,by dsimp [w] at lo; omega⟩
    else if hi : i.val<L then ⟨w+(m (mid i (by omega) hi)).val,by have := (m (mid i (by omega) hi)).isLt; omega⟩
    else ⟨i.val-L,by omega⟩
  refine ⟨b-w,(cover_iff_pairInvolution _ _).mpr ⟨mate,fun i => ?_⟩⟩
  by_cases lo : i.val<w
  · have eq : (mate i).val=i.val+L := by simp [mate,lo]
    have inv : mate (mate i)=i := by apply Fin.ext; simp [mate,eq,show ¬ i.val+L<w by omega,show ¬ i.val+L<L by omega]
    refine ⟨inv,fun e => by have := congrArg Fin.val e; omega,fun _ => ?_⟩
    change a (b-w+i.val) < a (b-w+(mate i).val)
    rw [eq,Int.natCast_add,← Int.add_assoc]; apply drift
  by_cases hi : i.val<L
  · let j := mid i (by omega) hi
    have mj := (m j).isLt
    have eq : (mate i).val=w+(m j).val := by simp [mate,lo,hi,j]
    have lo' : ¬ (mate i).val<w := by omega
    have hi' : (mate i).val<L := by change (m j).val<n at mj; omega
    have mi : mid (mate i) (by omega) hi' = m j := Fin.ext (by dsimp [mid]; omega)
    have eq' : (mate (mate i)).val=w+(m (m j)).val := by simp only [mate,lo',hi',↓reduceDIte,mi]
    refine ⟨Fin.ext (by rw [eq',(hm j).1]; dsimp [j,mid]; omega),?_,?_⟩
    · intro e; apply (hm j).2.1; apply Fin.ext; have h := congrArg Fin.val e; change (m j).val = i.val-w; omega
    · intro lt
      have h := (hm j).2.2 (show j < m j by change i.val-w < (m j).val; change i.val < (mate i).val at lt; omega)
      change a (b+j.val)<a (b+(m j).val) at h
      have ej : b-w+i.val=b+j.val := by dsimp [j,mid]; omega
      have em : b-w+(mate i).val=b+(m j).val := by rw [eq,Int.natCast_add]; omega
      simpa only [ej,em] using h
  · have eq : (mate i).val=i.val-L := by simp [mate,lo,hi]
    have less : (mate i).val<w := by dsimp [w]; omega
    refine ⟨Fin.ext (by simp only [mate,less,↓reduceDIte]; rw [eq]; omega),?_,?_⟩
    · intro e; have h := congrArg Fin.val e; omega
    · intro h; change i.val < (mate i).val at h; omega


def Matched {α : Type} (P : α → Prop) (E : α → α → Prop) :=
  ∃ m : α → α, ∀ x, P x → P (m x) ∧ m (m x)=x ∧ E x (m x)

private theorem matched_union {α} {P Q S : α → Prop} {E : α → α → Prop}
    (p : Matched P E) (q : Matched Q E) (dis : ∀ x, P x → ¬ Q x)
    (eq : ∀ x, S x ↔ P x ∨ Q x) : Matched S E := by
  classical
  obtain ⟨f,hf⟩ := p
  obtain ⟨g,hg⟩ := q
  let m x := if P x then f x else g x
  refine ⟨m,fun x hx => ?_⟩
  rcases (eq x).mp hx with h | h
  · have ⟨lands,inv,edge⟩ := hf x h
    simpa only [m,ite_eq_left h,ite_eq_left lands] using And.intro ((eq _).mpr (.inl lands)) ⟨inv,edge⟩
  · have ⟨lands,inv,edge⟩ := hg x h
    have nx := fun hp => dis x hp h
    have ng := fun hp => dis _ hp lands
    simpa only [m,ite_eq_right nx,ite_eq_right ng] using And.intro ((eq _).mpr (.inr lands)) ⟨inv,edge⟩

private abbrev Cell := Nat × Nat

private def Rect (row rows col width : Nat) (x : Cell) :=
  row ≤ x.1 ∧ x.1 < row+rows ∧ col ≤ x.2 ∧ x.2 < col+width

private theorem rect_cols {E} {p n c w v}
    (a : Matched (Rect p n c w) E) (b : Matched (Rect p n (c+w) v) E) :
    Matched (Rect p n c (w+v)) E := by
  apply matched_union a b <;> unfold Rect <;> intros <;> omega

private theorem rect_rows {E} {p n k c w}
    (a : Matched (Rect p n c w) E) (b : Matched (Rect (p+n) k c w) E) :
    Matched (Rect p (n+k) c w) E := by
  apply matched_union a b <;> unfold Rect <;> intros <;> omega

private def Earlier (x y : Cell) := x.1 < y.1 ∨ (x.1=y.1 ∧ x.2<y.2)

private def GridEdge (v : Cell → Int) (x y : Cell) :=
  (Earlier x y ∧ v x < v y) ∨ (Earlier y x ∧ v y < v x)

private theorem two_rows (v : Cell → Int) (inc : ∀ p c, v (p,c)<v (p+1,c))
    (p c w : Nat) : Matched (Rect p 2 c w) (GridEdge v) := by
  let m (x : Cell) := (if x.1=p then p+1 else p,x.2)
  refine ⟨m,fun ⟨i,j⟩ h => ?_⟩
  unfold Rect at h
  have cases' : i=p ∨ i=p+1 := by dsimp at h; omega
  rcases cases' with rfl | rfl <;> simp [m,Rect,GridEdge,Earlier,inc] at * <;> omega

private theorem three_rows (v : Cell → Int) (inc : ∀ p c, v (p,c)<v (p+1,c))
    (p c k : Nat) : Matched (Rect p 3 c (2*k)) (GridEdge v) := by
  induction k with
  | zero => exact ⟨id,fun x h => by simp [Rect] at h; omega⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    apply rect_cols ih
    let d := c+2*k
    let A : Cell := (p,d)
    let B : Cell := (p,d+1)
    let C : Cell := (p+1,d)
    let D : Cell := (p+1,d+1)
    let F : Cell := (p+2,d)
    let G : Cell := (p+2,d+1)
    have edges := And.intro (inc p d) (And.intro (inc p (d+1))
      (And.intro (inc (p+1) d) (inc (p+1) (d+1))))
    change v A < v C ∧ v B < v D ∧ v C < v F ∧ v D < v G at edges
    have allCells (x) (hx : Rect p 3 d 2 x) :
        x=A ∨ x=B ∨ x=C ∨ x=D ∨ x=F ∨ x=G := by
      obtain ⟨i,j⟩ := x; simp [Rect,A,B,C,D,F,G] at *; omega
    by_cases cross : v A < v G
    · let m (x : Cell) := if x=A then G else if x=G then A else if x=B then D
                          else if x=D then B else if x=C then F else C
      refine ⟨m,fun x hx => ?_⟩
      rcases allCells x hx with h|h|h|h|h|h <;> subst x <;>
        simp [m,Rect,GridEdge,Earlier,A,B,C,D,F,G,d] at * <;> omega
    · let m (x : Cell) := if x=B then F else if x=F then B else if x=A then C
                          else if x=C then A else if x=D then G else D
      refine ⟨m,fun x hx => ?_⟩
      rcases allCells x hx with h|h|h|h|h|h <;> subst x <;>
        simp [m,Rect,GridEdge,Earlier,A,B,C,D,F,G,d] at * <;> omega

private theorem grid_rect (v : Cell → Int) (inc : ∀ p c, v (p,c)<v (p+1,c))
    (p n c w : Nat) (hn : 2 ≤ n) (parity : n%2=0 ∨ w%2=0) :
    Matched (Rect p n c w) (GridEdge v) := by
  by_cases two : n=2
  · subst n; exact two_rows v inc p c w
  by_cases three : n=3
  · subst n
    have eq : 2*(w/2)=w := by omega
    exact eq ▸ three_rows v inc p c (w/2)
  have rest := grid_rect v inc (p+2) (n-2) c w (by omega) (by omega)
  have h := rect_rows (two_rows v inc p c w) rest
  simpa only [show 2+(n-2)=n by omega] using h
termination_by n

/-- Write time in rows of length L. The first d columns have q+1 entries,
the rest have q. A rectangle with odd height has even width, so its first
three rows split into 3-by-2 rectangles. Pair the other rows vertically. -/
private theorem long_grid {r L : Nat} (hL : 1≤L) (hr : L≤r) (a : Int → Int)
    (drift : ∀ t, a t<a (t+L)) : HasAscPairing (r := r) (fun i => a i.val) := by
  let q := 2*r/L
  let d := 2*r%L
  have div := Nat.mod_add_div (2*r) L
  have eq : d+L*q=2*r := div
  have rem : d<L := Nat.mod_lt _ hL
  have q₂ : 2≤q := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  let idx (x : Cell) := x.1*L+x.2
  let v (x : Cell) := a (idx x)
  have inc (p c) : v (p,c)<v (p+1,c) := by
    simpa [v,idx,Int.add_mul,Int.natCast_add,Int.add_right_comm] using drift (p*L+c : Nat)
  have par : (q+1)%2=0 ∨ d%2=0 := by
    have e := congrArg (·%2) eq
    change (d+L*q)%2 = (2*r)%2 at e
    rw [Nat.add_mod,Nat.mul_mod L q] at e
    rcases Nat.mod_two_eq_zero_or_one q with h|h <;> simp [h] at e ⊢ <;> omega
  have par' : q%2=0 ∨ (L-d)%2=0 := by
    have e := congrArg (·%2) eq
    change (d+L*q)%2 = (2*r)%2 at e
    rw [Nat.add_mod,Nat.mul_mod L q] at e
    rcases Nat.mod_two_eq_zero_or_one q with h|h <;> simp [h] at e ⊢ <;> omega
  let P (x : Cell) := x.2<L ∧ idx x<2*r
  have splitP (x : Cell) : P x ↔ Rect 0 (q+1) 0 d x ∨ Rect 0 q (0+d) (L-d) x := by
    dsimp [P,Rect,idx]; rw [Nat.mul_comm x.1 L]
    have bounds (h : x.1<q) := Nat.mul_le_mul_left L (show x.1+1≤q from h)
    have bounds' (h : q<x.1) := Nat.mul_le_mul_left L (show q+1≤x.1 from h)
    by_cases e : x.1=q
    · rw [e]; omega
    · by_cases lt : x.1<q
      · have b := bounds lt; rw [Nat.mul_succ] at b; omega
      · have b := bounds' (by omega); rw [Nat.mul_succ] at b; omega
  obtain ⟨m,hm⟩ := matched_union (grid_rect v inc 0 (q+1) 0 d (by omega) par)
    (grid_rect v inc 0 q (0+d) (L-d) q₂ par') (by unfold Rect; intros; omega) splitP
  let cell (i : Fin (2*r)) : Cell := (i.val/L,i.val%L)
  have decode (i) : idx (cell i)=i.val := by simp [idx,cell,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have valid (i) : P (cell i) := ⟨Nat.mod_lt _ hL,by rw [decode]; exact i.isLt⟩
  let mate (i : Fin (2*r)) : Fin (2*r) := ⟨idx (m (cell i)),(hm _ (valid i)).1.2⟩
  have back (i) : cell (mate i)=m (cell i) := by
    have h := (hm _ (valid i)).1.1
    apply Prod.ext
    · change ((m (cell i)).1*L+(m (cell i)).2)/L=(m (cell i)).1
      rw [Nat.mul_comm,Nat.mul_add_div hL,Nat.div_eq_of_lt h,Nat.add_zero]
    · simp [cell,mate,idx,Nat.mod_eq_of_lt h]
  have ordered (x y : Cell) (hx : P x) (e : Earlier x y) : idx x < idx y := by
    obtain ⟨cx,_⟩ := hx
    rcases e with lt | ⟨eqr,lt⟩
    · have b' := Nat.mul_le_mul_right L (show x.1+1≤y.1 from lt)
      simp only [Nat.add_mul,Nat.one_mul] at b'; dsimp [idx]; omega
    · dsimp [idx]; rw [eqr]; omega
  apply (cover_iff_pairInvolution _ _).mpr
  refine ⟨mate,fun i => ?_⟩
  have ⟨lands,inv,edge⟩ := hm _ (valid i)
  have invol : mate (mate i)=i := Fin.ext (by change idx (m (cell (mate i)))=i.val; rw [back,inv,decode])
  have forward : Earlier (cell i) (m (cell i)) → i.val<(mate i).val := fun e => by
    simpa only [decode] using ordered _ _ (valid i) e
  have backward : Earlier (m (cell i)) (cell i) → (mate i).val<i.val := fun e => by
    simpa only [decode] using ordered _ _ lands e
  rcases edge with ⟨e,lt⟩|⟨e,_⟩
  · have h := forward e
    refine ⟨invol,fun eqi => by rw [eqi] at h; omega,fun _ => ?_⟩
    simpa only [v,decode] using lt
  · have h := backward e
    exact ⟨invol,fun eqi => by rw [eqi] at h; omega,fun gt => by change i.val<(mate i).val at gt; omega⟩


theorem uniform_drift_good_of_period_le_add_two {r L : Nat} (hr : 2≤r) (hL : 1≤L)
    (short : L≤r+2) (a : Int → Int) (drift : ∀ t, a t<a (t+L)) :
    ∃ s : Int, HasAscPairing (r := r) (fun i => a (s+i.val)) := by
  by_cases small : L≤r
  · exact ⟨0,by simpa using long_grid hL small a drift⟩
  obtain ⟨b,pairs⟩ := high_pair L a drift
  by_cases one : L=r+1
  · have step : ∃ t : Int, a t<a (t+1) := by
      rcases pairs with h|h
      · exact ⟨b,h.1⟩
      · by_cases e : a b<a (b+1)
        · exact ⟨b,e⟩
        · exact ⟨b+1,by rw [show b+1+1=b+2 by omega]; omega⟩
    obtain ⟨t,ht⟩ := step
    apply shell_pairs (by omega) (by omega) a drift t
    rw [show 2*(L-r)=2 by omega]
    refine ⟨Fin.rev,fun i => ⟨Fin.rev_rev i,?_,?_⟩⟩
    · intro e; have h := congrArg Fin.val e; simp [Fin.rev] at h; omega
    · intro lt; have e : i.val=0 := by change i.val<2-(i.val+1) at lt; omega
      simpa [Fin.rev,e] using ht
  · apply shell_pairs (by omega) (by omega) a drift b
    rw [show 2*(L-r)=4 by omega]
    rcases pairs with ⟨u,v⟩|⟨u,v⟩
    · let m : Fin 4 → Fin 4 := fun i => #[1,0,3,2][i.val]!
      have valid : ∀ i, m (m i)=i ∧ m i≠i ∧ (i<m i → (i.val=0 ∧ (m i).val=1) ∨ (i.val=2 ∧ (m i).val=3)) := by decide +kernel
      refine ⟨m,fun i => ⟨(valid i).1,(valid i).2.1,fun lt => ?_⟩⟩
      rcases (valid i).2.2 lt with ⟨e,f⟩|⟨e,f⟩ <;> simp [e,f] <;> assumption
    · let m : Fin 4 → Fin 4 := fun i => #[2,3,0,1][i.val]!
      have valid : ∀ i, m (m i)=i ∧ m i≠i ∧ (i<m i → (i.val=0 ∧ (m i).val=2) ∨ (i.val=1 ∧ (m i).val=3)) := by decide +kernel
      refine ⟨m,fun i => ⟨(valid i).1,(valid i).2.1,fun lt => ?_⟩⟩
      rcases (valid i).2.2 lt with ⟨e,f⟩|⟨e,f⟩ <;> simp [e,f] <;> assumption

theorem negative_drift_good_of_period_le_add_two {r L : Nat} (hr : 2≤r) (hL : 1≤L)
    (short : L≤r+2) (a : Int → Int) (drift : ∀ t, a (t+L)<a t) :
    ∃ s : Int, HasDescPairing (r := r) (fun i => a (s+i.val)) := by
  obtain ⟨s,hs⟩ := uniform_drift_good_of_period_le_add_two hr hL short (fun t => -a t)
    (fun t => Int.neg_lt_neg (drift t))
  obtain ⟨m,hm⟩ := (cover_iff_pairInvolution _ _).mp hs
  exact ⟨s,(cover_iff_pairInvolution _ _).mpr ⟨m,fun i => ⟨(hm i).1,(hm i).2.1,
    fun lt => Int.neg_lt_neg_iff.mp ((hm i).2.2 lt)⟩⟩⟩


theorem layer_trans {L : Nat} (D : LayeredDrift L) {t u v : Int}
    (a : D.LayeredLt t u) (b : D.LayeredLt u v) : D.LayeredLt t v := by
  obtain ⟨h,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact ⟨h,by omega⟩

theorem layer_irrefl {L} (D : LayeredDrift L) (t : Int) : ¬ D.LayeredLt t t := by
  rintro ⟨h,p⟩; omega

private theorem layer_total {L} (D : LayeredDrift L) (h : 0<L) {t u : Int}
    (ne : t≠u) : D.LayeredLt t u ∨ D.LayeredLt u t := by
  have key : phase h t = phase h u → height D h t = height D h u → False := by
    intro ph eq
    have pos : (0:Int)<L := by omega
    have re : t%L=u%L := by
      have e := congrArg Fin.val ph
      dsimp [phase] at e
      have := Int.emod_nonneg t (show (L:Int)≠0 by omega)
      have := Int.emod_nonneg u (show (L:Int)≠0 by omega)
      omega
    simp only [height,ph,Int.add_right_inj] at eq
    have quo : t/L=u/L := by
      cases sg : D.sign (phase h u) <;> simp [sg] at eq <;> exact Int.eq_of_mul_eq_mul_left (by omega) eq
    have et := Int.emod_add_mul_ediv t (L:Int)
    have eu := Int.emod_add_mul_ediv u (L:Int)
    rw [re,quo] at et; omega
  unfold LayeredDrift.LayeredLt
  by_cases ph : phase h t = phase h u
  · have unequal := key ph
    by_cases e : height D h t < height D h u
    · exact .inl ⟨h,by rw [ph]; omega⟩
    · rcases Int.lt_trichotomy (height D h t) (height D h u) with x|x|x
      · contradiction
      · exact False.elim (unequal x)
      · exact .inr ⟨h,.inr ⟨congrArg D.layer ph.symm,.inl x⟩⟩
  · have nv : (phase h t).val ≠ (phase h u).val := fun eq => ph (Fin.ext eq)
    by_cases lt : D.layer (phase h t)<D.layer (phase h u) ∨
      (D.layer (phase h t)=D.layer (phase h u) ∧
        (height D h t<height D h u ∨ (height D h t=height D h u ∧ phase h t<phase h u)))
    · exact .inl ⟨h,lt⟩
    · exact .inr ⟨h,by omega⟩

theorem count_strict {α} (p q : α → Bool) (xs : List α)
    (sub : ∀ i ∈ xs, p i → q i) (strict : ∃ i ∈ xs, q i ∧ ¬ p i) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at strict
  | cons x xs ih =>
    have incl : ∀ i ∈ xs, p i → q i := fun i hi => sub i (by simp [hi])
    have le : xs.countP p ≤ xs.countP q := List.countP_mono_left (by exact incl)
    simp only [List.countP_cons]
    obtain ⟨y,hy,hq,hp⟩ := strict
    cases List.mem_cons.mp hy with
    | inl e => subst y; simp [hq,hp]; omega
    | inr e =>
      have := ih incl ⟨y,e,hq,hp⟩
      have := sub x (by simp)
      split <;> split <;> simp_all <;> omega

theorem layered_drift_realizes_slice {L : Nat} (hL : 1≤L) (D : LayeredDrift L)
    (s : Int) (N : Nat) : ∃ a : Fin N → Int, Function.Injective a ∧
      ∀ i j, a i<a j ↔ D.LayeredLt (s+i.val) (s+j.val) := by
  classical
  let t (i : Fin N) := s+i.val
  let p (j i : Fin N) := decide (D.LayeredLt (t i) (t j))
  let a (i : Fin N) : Int := (List.finRange N).countP (p i)
  have mono (i j) (lt : D.LayeredLt (t i) (t j)) : a i<a j := by
    apply Int.ofNat_lt.mpr
    apply count_strict
    · intro k _ h; simp [p] at h ⊢; exact layer_trans D h lt
    · exact ⟨i,by simp,by simpa [p] using lt,by simp [p,layer_irrefl]⟩
  have tri (i j : Fin N) (ne : i≠j) := layer_total D hL (t := t i) (u := t j) (by
    intro e; apply ne; apply Fin.ext; dsimp [t] at e; omega)
  refine ⟨a,fun i j eq => ?_,fun i j => ⟨fun h => ?_,mono i j⟩⟩
  · apply Classical.byContradiction; intro ne
    rcases tri i j ne with lt|gt <;> first | have := mono i j lt; omega | have := mono j i gt; omega
  · have ne : i≠j := fun e => by subst j; omega
    rcases tri i j ne with lt|gt
    · exact lt
    · have := mono j i gt; omega


private def EventuallyLE {ι : Type} (v : ι → Int → Int) (i j : ι) (h : Int) :=
  ∃ K : Int, ∀ k, K≤k → v i k ≤ v j (k+h)

private def EventuallyLT {ι : Type} (v : ι → Int → Int) (i j : ι) (h : Int) :=
  ∃ K : Int, ∀ k, K≤k → v i k < v j (k+h)

private theorem eventual_refl {ι} (v : ι → Int → Int) (i) : EventuallyLE v i i 0 :=
  ⟨0,fun k _ => by simp⟩

private theorem eventual_add {ι} {v : ι → Int → Int} {i j l x y}
    (a : EventuallyLE v i j x) (b : EventuallyLE v j l y) : EventuallyLE v i l (x+y) := by
  obtain ⟨A,ha⟩ := a; obtain ⟨B,hb⟩ := b
  exact ⟨max A (B-x),fun k hk => by
    rw [← Int.add_assoc]; exact Int.le_trans (ha k (by omega)) (hb _ (by omega))⟩

private theorem eventual_repeat {ι} {v : ι → Int → Int} {i h}
    (e : EventuallyLE v i i h) (n : Nat) : EventuallyLE v i i (n*h) := by
  induction n with
  | zero => simpa using eventual_refl v i
  | succ n ih => simpa [Int.add_mul] using eventual_add ih e

def signed (b : Bool) (x : Int) := if b then x else -x

theorem signed_add (b) (x y : Int) : signed b (x+y)=signed b x+signed b y := by
  cases b <;> simp [signed] <;> omega

theorem signed_twice (b) (x : Int) : signed b (signed b x)=x := by cases b <;> simp [signed]

private theorem eventual_sign {ι} {v : ι → Int → Int} (i : ι)
    (sep : ∀ h : Int, h≠0 → ∀ K : Int, ∃ k, K≤k ∧ v i k≠v i (k+h)) :
    ∃ b, ∀ h, EventuallyLE v i i h → 0≤signed b h := by
  by_cases pos : ∃ p, 0<p ∧ EventuallyLE v i i p
  · obtain ⟨p,hp,ep⟩ := pos
    refine ⟨true,fun h eh => ?_⟩
    change 0≤h
    apply Classical.byContradiction; intro neg
    have m : (((-h-1).toNat:Nat):Int) = -h-1 := by omega
    have n : ((p.toNat:Nat):Int) = p := by omega
    have rev := eventual_add (eventual_repeat ep (-h-1).toNat) (eventual_repeat eh p.toNat)
    rw [m,n,show (-h-1)*p + p*h = -p by grind] at rev
    obtain ⟨A,ha⟩ := ep; obtain ⟨B,hb⟩ := rev
    obtain ⟨k,hk,ne⟩ := sep p (by omega) (max A (B-p))
    have := ha k (by omega)
    have b := hb (k+p) (by omega)
    rw [show k+p+-p=k by omega] at b; omega
  · exact ⟨false,fun h eh => by change 0 ≤ -h; by_cases p : 0<h
                                · exact False.elim (pos ⟨h,p,eh⟩)
                                · omega⟩

theorem int_minimum (P : Int → Prop) (ex : ∃ x, P x) (bound : ∃ b, ∀ x, P x → b≤x) :
    ∃ m, P m ∧ ∀ x, P x → m≤x := by
  obtain ⟨x,hx⟩ := ex
  obtain ⟨b,hb⟩ := bound
  have fit := hb x hx
  let Q (j : Nat) := P (b+j)
  have e : Q (x-b).toNat := by unfold Q; rwa [show b+((x-b).toNat:Int)=x by omega]
  obtain ⟨k,hk,least⟩ := least_witness Q _ e
  refine ⟨b+k,hk,fun y hy => ?_⟩
  have yb := hb y hy
  have qy : Q (y-b).toNat := by unfold Q; rwa [show b+((y-b).toNat:Int)=y by omega]
  have le : ¬ (y-b).toNat < k := fun h => least _ h qy
  omega

/-- Reachability here means eventual comparison after some period shift.
Choose a representative of each mutual reachability class. The return path
bounds the signed shifts from the representative below. Their minima give
weak offset inequalities. Counting strict predecessors at tied offsets
makes those inequalities strict, using ranks smaller than L. -/
private theorem eventual_normal_form {L : Nat} (hL : 0<L) (v : Fin L → Int → Int)
    (sep : ∀ i (h : Int), h≠0 → ∀ K : Int, ∃ k, K≤k ∧ v i k≠v i (k+h)) :
    ∃ D : LayeredDrift L, ∀ i j x, EventuallyLT v i j x →
      D.layer i<D.layer j ∨ (D.layer i=D.layer j ∧
        D.offset i < D.offset j + signed (D.sign j) (L*x)) := by
  classical
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let reach (i j : Fin L) := ∃ h, EventuallyLE v i j h
  have refl (i) : reach i i := ⟨0,eventual_refl v i⟩
  have trans {i j k} (p : reach i j) (q : reach j k) : reach i k := by
    obtain ⟨x,hx⟩ := p; obtain ⟨y,hy⟩ := q; exact ⟨_,eventual_add hx hy⟩
  let comp (i j : Fin L) := reach i j ∧ reach j i
  let root (i : Fin L) := Classical.epsilon (comp i)
  have same (i) : comp i (root i) := Classical.epsilon_spec ⟨i,refl i,refl i⟩
  have root_eq {i j} (ij : reach i j) (ji : reach j i) : root i=root j := by
    apply congrArg Classical.epsilon; funext k; apply propext
    exact ⟨fun ⟨a,b⟩ => ⟨trans ji a,trans b ij⟩,fun ⟨a,b⟩ => ⟨trans ij a,trans b ji⟩⟩
  let rank (i : Fin L) := (List.finRange L).countP (fun j => decide (reach j i))
  have rank_eq {i j} (ij : reach i j) (ji : reach j i) : rank i=rank j := by
    unfold rank; congr 1; funext k; simp only [decide_eq_decide]; exact ⟨fun h => trans h ij,fun h => trans h ji⟩
  let layer (i : Fin L) := rank i * L + (root i).val
  have layer_root {i j} (eq : layer i=layer j) : root i=root j := by
    apply Fin.ext
    have congr := congrArg (·%L) eq
    simpa [layer,Nat.mod_eq_of_lt (root i).isLt,Nat.mod_eq_of_lt (root j).isLt] using congr
  let sign (i : Fin L) := (eventual_sign i (sep i)).choose
  have sign_ok i := (eventual_sign i (sep i)).choose_spec
  let b (i : Fin L) := sign (root i)
  let P (i : Fin L) (z : Int) := EventuallyLE v (root i) i (signed (b i) z)
  have exists_min i : ∃ m, P i m ∧ ∀ z, P i z → m≤z := by
    obtain ⟨f,hf⟩ := (same i).2
    obtain ⟨g,hg⟩ := (same i).1
    apply int_minimum
    · exact ⟨signed (b i) f,by simpa only [P,signed_twice] using hf⟩
    · refine ⟨-signed (b i) g,fun z hz => ?_⟩
      have h := sign_ok (root i) _ (eventual_add hz hg)
      change 0≤signed (b i) (signed (b i) z+g) at h
      rw [signed_add,signed_twice] at h; omega
  let dist (i : Fin L) := (exists_min i).choose
  let shift (i : Fin L) := signed (b i) (dist i)
  let precedes (i j : Fin L) := EventuallyLT v i j (shift j-shift i)
  have irr i : ¬ precedes i i := by
    rintro ⟨K,h⟩
    have := h K (Int.le_refl _); simp at this
  have tr {i j k} (p : precedes i j) (q : precedes j k) : precedes i k := by
    obtain ⟨A,ha⟩ := p; obtain ⟨B,hb⟩ := q
    refine ⟨max A (B-(shift j-shift i)),fun t ht => ?_⟩
    have h := Int.lt_trans (ha t (by omega)) (hb _ (by omega))
    rwa [show t+(shift j-shift i)+(shift k-shift j)=t+(shift k-shift i) by omega] at h
  let tie (i : Fin L) := (List.finRange L).countP (fun j => decide (precedes j i))
  have small (i) : tie i<L := by
    have le := List.countP_le_length (p := fun j => decide (precedes j i)) (l := List.finRange L)
    have ne : tie i ≠ (List.finRange L).length := fun eq => irr i (by
      have := List.countP_eq_length.mp eq i (by simp); simpa using this)
    simp only [List.length_finRange] at le ne; change (List.finRange L).countP _ < L; dsimp [tie] at ne; omega
  have tie_lt {i j} (h : precedes i j) : tie i<tie j := by
    apply count_strict
    · intro k _ hk; simp at hk ⊢; exact tr hk h
    · exact ⟨i,by simp,by simpa using h,by simp [irr]⟩
  let offset (i : Fin L) : Int := -(L:Int)*dist i + tie i
  refine ⟨⟨layer,offset,b,fun i j eq => congrArg sign (layer_root eq)⟩,fun i j x ex => ?_⟩
  have wx : EventuallyLE v i j x := by obtain ⟨K,h⟩ := ex; exact ⟨K,fun k hk => Int.le_of_lt (h k hk)⟩
  have ij : reach i j := ⟨x,wx⟩
  by_cases ji : reach j i
  · have er := root_eq ij ji
    have eb : b i=b j := congrArg sign er
    refine .inr ⟨by simp [layer,er,rank_eq ij ji],?_⟩
    have firstPath := (exists_min i).choose_spec.1
    change EventuallyLE v (root i) i (shift i) at firstPath
    have path := eventual_add firstPath wx
    rw [er] at path
    have ge := (exists_min j).choose_spec.2 (dist i+signed (b j) x) (by
      simpa only [P,signed_add,signed_twice,← eb,shift] using path)
    change dist j≤dist i+signed (b j) x at ge
    have scale : signed (b j) ((L:Int)*x)=(L:Int)*signed (b j) x := by cases b j <;> simp [signed] <;> grind
    change offset i < offset j + signed (b j) ((L:Int)*x)
    rw [scale]
    by_cases eq : dist j=dist i+signed (b j) x
    · have sh : shift j-shift i=x := by simp [shift,eq,signed_add,signed_twice,eb]; omega
      have ht := tie_lt (i := i) (j := j) (by simpa only [precedes,sh] using ex)
      dsimp [offset]; rw [eq]; grind
    · have le : dist j+1≤dist i+signed (b j) x := by omega
      have mul := Int.mul_le_mul_of_nonneg_left le (show 0≤(L:Int) by omega)
      have ti := small i
      dsimp [offset]; simp only [Int.mul_add,Int.mul_one] at mul; grind
  · left
    have strict : rank i<rank j := by
      apply count_strict
      · intro k _ hk; simp at hk ⊢; exact trans hk ij
      · exact ⟨j,by simp,by simp [refl],by simp [ji]⟩
    have le := Nat.mul_le_mul_right L (show rank i+1≤rank j from strict)
    simp only [Nat.add_mul,Nat.one_mul] at le
    change layer i<layer j; dsimp [layer]; have := (root i).isLt; omega


private theorem periodic_shift {r L} {a : Nat → Int} (per : LocalPeriodic r L a)
    (s k : Nat) (i j : Fin (2*r)) (h : a (s+i.val)<a (s+j.val)) :
    a (s+k*L+i.val)<a (s+k*L+j.val) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [Nat.succ_mul,Nat.add_assoc] using (per (s+k*L) i j).mp ih

theorem closed_walk_layered_normal_form {r L : Nat} (hL : 1≤L) (a : Nat → Int)
    (inj : Function.Injective a) (per : LocalPeriodic r L a) :
    ∃ D : LayeredDrift L, ∀ t u : Nat, t<u → u-t<2*r →
      (a t<a u ↔ D.LayeredLt t u) := by
  let v (i : Fin L) (k : Int) := a ((k*L+i.val).toNat)
  have pos : (0:Int)<L := by omega
  have sep (i : Fin L) (h : Int) (ne : h≠0) (K : Int) :
      ∃ k, K≤k ∧ v i k≠v i (k+h) := by
    let k := max K (max 0 (-h))
    have p : 0≤k := by dsimp [k]; omega
    have q : 0≤k+h := by dsimp [k]; omega
    refine ⟨k,by dsimp [k]; omega,fun e => ?_⟩
    have eq := inj e
    change (k*L+i.val).toNat=((k+h)*L+i.val).toNat at eq
    have p' := Int.mul_nonneg p (Int.le_of_lt pos)
    have q' := Int.mul_nonneg q (Int.le_of_lt pos)
    have mul : k*(L:Int)=(k+h)*L := by omega
    have eq' := Int.eq_of_mul_eq_mul_right (show (L:Int)≠0 by omega) mul
    omega
  obtain ⟨D,ord⟩ := eventual_normal_form hL v sep
  let row (t : Nat) : Int := (t:Int)/L
  let col (t : Nat) := phase hL (t:Int)
  have reconstruct (t : Nat) : row t * L + (col t).val = (t:Int) := by
    have e := Int.emod_add_mul_ediv (t:Int) (L:Int)
    have nn := Int.emod_nonneg (t:Int) (show (L:Int)≠0 by omega)
    dsimp [row,col,phase]; rw [Int.mul_comm]; omega
  have edge (s : Nat) (i j : Fin (2*r)) (lt : a (s+i.val)<a (s+j.val)) :
      D.LayeredLt (s+i.val:Nat) (s+j.val:Nat) := by
    let t := s+i.val
    let u := s+j.val
    let h := row u-row t
    have ev : EventuallyLT v (col t) (col u) h := by
      refine ⟨row t,fun k hk => ?_⟩
      let n := (k-row t).toNat
      have kn : (n:Int)=k-row t := by dsimp [n]; omega
      have key (z : Nat) : ((row z+n)*L+(col z).val).toNat = z+n*L := by
        rw [Int.add_mul,Int.add_right_comm,reconstruct]
        change ((z+n*L:Nat):Int).toNat=z+n*L
        rfl
      have e : k=row t+n := by omega
      have f : k+h=row u+n := by dsimp [h]; omega
      change a ((k*L+(col t).val).toNat)<a (((k+h)*L+(col u).val).toNat)
      rw [f,e,key,key]; simpa [t,u,Nat.add_right_comm] using periodic_shift per s n i j lt
    rcases ord _ _ _ ev with lower | ⟨equal,off⟩
    · exact ⟨hL,.inl lower⟩
    refine ⟨hL,.inr ⟨equal,.inl ?_⟩⟩
    have eb := D.sign_const _ _ equal
    change D.offset (col t) + (if D.sign (col t) then (L:Int) else -L) * row t <
      D.offset (col u) + (if D.sign (col u) then (L:Int) else -L) * row u
    rw [eb]; cases b : D.sign (col u) <;> simp [signed,h,b,Int.mul_sub] at off ⊢ <;> grind
  refine ⟨D, fun t u lt dist => ?_⟩
  let i : Fin (2*r) := ⟨0,by omega⟩
  let j : Fin (2*r) := ⟨u-t,dist⟩
  have align : t+j.val=u := by dsimp [j]; omega
  constructor
  · intro e; simpa only [align,i,Nat.add_zero] using edge t i j (by simpa [i,align] using e)
  · intro h; apply Classical.byContradiction; intro no
    have ne : a t≠a u := fun e => by have := inj e; omega
    have rev := edge t j i (by simp only [align,i,Nat.add_zero]; omega)
    simp only [align,i,Nat.add_zero] at rev
    exact layer_irrefl D _ (layer_trans D h rev)


def OpenEdge (op : Nat → Bool) (i j : Nat) :=
  (i<j ∧ op i=true ∧ op j=false) ∨ (j<i ∧ op j=true ∧ op i=false)

theorem stack_matching (op : Nat → Bool) (H : Nat → Int) (t n : Nat)
    (stack : List Nat) (nd : stack.Nodup) (past : ∀ j ∈ stack, j<t ∧ op j=true)
    (size : (stack.length:Int)=H t) (ht : t≤n) (endH : H n=0)
    (positive : ∀ j, t≤j → j≤n → 0≤H j)
    (step : ∀ j, t≤j → j<n → H (j+1)=H j+(if op j then 1 else -1)) :
    Matched (fun j => j ∈ stack ∨ (t≤j ∧ j<n)) (OpenEdge op) := by
  by_cases done' : t=n
  · subst t; have e : stack=[] := List.length_eq_zero_iff.mp (by omega)
    subst stack; exact ⟨id,fun x hx => by simp at hx; omega⟩
  have next := step t (by omega) (by omega)
  cases flag : op t with
  | true =>
    have ne : t∉stack := fun h => by have := (past _ h).1; omega
    obtain ⟨m,hm⟩ := stack_matching op H (t+1) n (t::stack) (by simp [nd,ne])
      (by intro j h; rcases List.mem_cons.mp h with e|e; subst j; exact ⟨by omega,flag⟩
          have p := past j e; exact ⟨by omega,p.2⟩)
      (by simp [flag] at next; simp; omega) (by omega) endH
      (fun j h => positive j (by omega)) (fun j h => step j (by omega))
    have eq (x : Nat) : (x∈stack ∨ t≤x ∧ x<n) ↔ (x∈t::stack ∨ t+1≤x ∧ x<n) := by simp only [List.mem_cons]; by_cases p : x∈stack <;> simp [p] <;> omega
    exact ⟨m,fun x hx => by obtain ⟨l,i,e⟩ := hm x ((eq x).mp hx); exact ⟨(eq _).mpr l,i,e⟩⟩
  | false =>
    cases stack with
    | nil =>
      have := positive (t+1) (by omega) (by omega)
      simp [flag] at next; simp at size; omega
    | cons j js =>
      have ⟨jlt,jo⟩ := past j (by simp)
      have m := stack_matching op H (t+1) n js (List.nodup_cons.mp nd).2
        (by intro i hi; have e := past i (by simp [hi]); exact ⟨by omega,e.2⟩)
        (by simp [flag] at next; simp at size; omega) (by omega) endH
        (fun k h => positive k (by omega)) (fun k h => step k (by omega))
      have pair : Matched (fun k => k=j ∨ k=t) (OpenEdge op) := by
        refine ⟨fun x => if x=j then t else j,fun x hx => ?_⟩
        have ne : t≠j := by omega
        rcases hx with e|e <;> subst x <;> simp [OpenEdge,flag,jo,ne,jlt]
      apply matched_union pair m
      · intro x hx; have nj := (List.nodup_cons.mp nd).1
        have nt : t∉js := fun h => by have := (past t (by simp [h])).1; omega
        rcases hx with rfl|rfl <;> simp_all <;> omega
      · intro x; simp only [List.mem_cons]; by_cases p : x∈js <;> simp [p] <;> omega
termination_by n-t

private def balance (op : Nat → Bool) : Nat → Int
  | 0 => 0
  | n+1 => balance op n + (if op n then 1 else -1)

private theorem balance_count (op : Nat → Bool) (n : Nat) :
    balance op n=2*((List.range n).countP op:Int)-n := by
  induction n with
  | zero => simp [balance]
  | succ n ih => simp [balance,ih,List.range_succ,List.countP_append,List.countP_cons]; split <;> omega

private theorem last_minimum (f : Nat → Int) (n : Nat) :
    ∃ j, j≤n ∧ (∀ k, k≤n → f j≤f k) ∧ ∀ k, j<k → k≤n → f j<f k := by
  induction n with
  | zero => exact ⟨0,by omega,by intro k h; obtain rfl : k=0 := Nat.eq_zero_of_le_zero h; exact Int.le_refl _,by intros; omega⟩
  | succ n ih =>
    obtain ⟨j,hj,low,strict⟩ := ih
    by_cases h : f (n+1)≤f j
    · refine ⟨n+1,by omega,fun k hk => ?_,by intros; omega⟩
      by_cases e : k=n+1; simp [e]
      exact Int.le_trans h (low k (by omega))
    · refine ⟨j,by omega,fun k hk => ?_,fun k jk hk => ?_⟩
      · by_cases e : k=n+1; rw [e]; omega
        exact low k (by omega)
      · by_cases e : k=n+1; rw [e]; omega
        exact strict k jk (by omega)

/-- Rotate at the last minimum of the prefix balance. For odd length the
first opener is omitted. The remaining segment starts and ends at the same
height and never goes below it, so every closer can pop an opener. -/
private theorem rotate_matching {M : Nat} (pos : 0<M) (op : Nat → Bool)
    (period : ∀ j, op (M+j)=op j) (sum : balance op M=(M%2:Nat)) :
    ∃ b, b<M ∧ Matched (fun x => b+M%2≤x ∧ x<b+M) (OpenEdge op) := by
  let H := balance op
  obtain ⟨b,hb,low,strict⟩ := last_minimum H (M-1)
  have periodic (k : Nat) : H (M+k)=H k+M%2 := by
    induction k with
    | zero => simp only [Nat.add_zero]; change _ = 0 + _; simpa using sum
    | succ k ih =>
      change H (M+k)+(if op (M+k) then 1 else -1)=H k+(if op k then 1 else -1)+_
      rw [ih,period]; omega
  have ge (k : Nat) (lo : b+M%2≤k) (hi : k≤b+M) : H b+(M%2:Nat)≤H k := by
    by_cases h : k<M
    · by_cases eq : M%2=0
      · simpa [eq] using low k (by omega)
      · have := strict k (by omega) (by omega); omega
    · have e := periodic (k-M)
      rw [show M+(k-M)=k by omega] at e
      have := low (k-M) (by omega); omega
  have start : H (b+M%2)=H b+(M%2:Nat) := by
    by_cases e : M%2=0
    · simp [e]
    · have h := ge (b+M%2) (by omega) (by omega)
      have one : M%2=1 := by omega
      rw [one] at h ⊢
      change H b+(if op b then 1 else -1)=_
      change _ ≤ H b+(if op b then 1 else -1) at h
      cases ob : op b <;> simp [ob] at h ⊢ <;> omega
  let F k := H k-H b-(M%2:Nat)
  refine ⟨b,by omega,?_⟩
  have m := stack_matching op F (b+M%2) (b+M) [] (by simp) (by simp)
    (by simp [F,start]; omega) (by omega) (by simp [F,Nat.add_comm b M,periodic]; omega)
    (by intro k l h; have := ge k l h; dsimp [F]; omega)
    (by intro k _ _; change H k+(if op k then 1 else -1)-H b-_=H k-H b-_+_; omega)
  simpa only [List.not_mem_nil,false_or] using m


private def InDirection {L} (D : LayeredDrift L) (up : Bool) (x y : Int) :=
  if up then D.LayeredLt x y else D.LayeredLt y x

private theorem shift_phase {L} (h : 0<L) (t k : Int) :
    phase h (t+L*k)=phase h t := by apply Fin.ext; simp [phase]

private theorem shift_height {L} (D : LayeredDrift L) (h : 0<L) (t k : Int) :
    height D h (t+L*k)=height D h t+signed (D.sign (phase h t)) (L*k) := by
  simp only [height,shift_phase,Int.add_mul_ediv_left _ _ (show (L:Int)≠0 by omega)]
  cases D.sign (phase h t) <;> simp [signed,Int.mul_add] <;> grind

private theorem lift_order {L} (D : LayeredDrift L) (h : 0<L) (up : Bool)
    (x y k l : Int) (kl : k≤l) (ord : InDirection D up x y)
    (agree : D.layer (phase h x)=D.layer (phase h y) → k=l ∨ D.sign (phase h y)=up) :
    InDirection D up (x+L*k) (y+L*l) := by
  have le := Int.mul_le_mul_of_nonneg_left kl (show 0≤(L:Int) by omega)
  cases up <;> simp only [InDirection,↓reduceIte,Bool.false_eq_true] at ord ⊢ <;>
    obtain ⟨_,ord⟩ := ord <;> refine ⟨h,?_⟩ <;>
    simp only [shift_phase,shift_height] <;>
    by_cases eq : D.layer (phase h x)=D.layer (phase h y)
  all_goals try omega
  all_goals
    have eb := D.sign_const _ _ eq
    rcases agree eq with e|e
    · subst l; rw [eb]; omega
    · simp only [eb,e,signed,↓reduceIte,Bool.false_eq_true]; omega

private theorem count_index {α} [BEq α] [LawfulBEq α] (xs : List α) (nd : xs.Nodup)
    (cut : Nat) (fit : cut≤xs.length) :
    xs.countP (fun x => decide (xs.idxOf x<cut))=cut := by
  let p (x : α) := decide (xs.idxOf x<cut)
  have eq : (xs.take cut).countP p=(xs.take cut).length := by
    apply List.countP_eq_length.mpr
    intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
    subst x; simp [p,nd.idxOf_getElem]; simp at hi; omega
  have zero : (xs.drop cut).countP p=0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
    subst x; simp [p,nd.idxOf_getElem]
  change xs.countP p=cut
  have e := List.countP_append (p := p) (l₁ := xs.take cut) (l₂ := xs.drop cut)
  rw [List.take_append_drop,eq,zero,List.length_take] at e; omega

/-- The median phase selects the direction. If an opener and closer have
the same layer, that layer contains the median. Advancing the closer by
extra periods then preserves their strict comparison. -/
private theorem median_word {L M : Nat} (D : LayeredDrift L) (hL : 0<L) (hM : 0<M)
    (div : L ∣ M) :
    ∃ up : Bool, ∃ op : Nat → Bool, (∀ j, op (M+j)=op j) ∧ balance op M=(M%2:Nat) ∧
      (∀ i j : Nat, i<j → op i=true → op j=false → InDirection D up i j) ∧
      (∃ c : Fin L, D.sign c=up) := by
  classical
  obtain ⟨v,inj,realize⟩ := layered_drift_realizes_slice hL D 0 M
  let val (i : Nat) := if h : i<M then v ⟨i,h⟩ else 0
  let cmp (i j : Nat) := decide (val i≤val j)
  let xs := (List.range M).mergeSort cmp
  have perm : xs.Perm (List.range M) := List.mergeSort_perm ..
  have len : xs.length=M := by simp [xs]
  have nd : xs.Nodup := perm.nodup_iff.mpr List.nodup_range
  have sorted := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) (List.range M)
  let rank (i : Nat) := xs.idxOf i
  have member (i : Nat) : i<M ↔ i∈xs := by rw [perm.mem_iff]; simp
  have idx (i) (hi : i<M) : rank i<xs.length := List.idxOf_lt_length_of_mem ((member i).mp hi)
  have get (i) (hi : i<M) : xs[rank i]'(idx i hi)=i := by simp [rank]
  let center := xs[M/2]'(by omega)
  have cm : center<M := (member _).mpr (List.getElem_mem ..)
  have rankc : rank center=M/2 := nd.idxOf_getElem ..
  have order (i j : Nat) (hi : i<M) (hj : j<M) (lt : rank i<rank j) :
      D.LayeredLt i j := by
    have le := sorted.rel_getElem_of_lt (i := rank i) (j := rank j) (hi := idx i hi) (hj := idx j hj) lt
    change cmp (xs[rank i]'(idx i hi)) (xs[rank j]'(idx j hj))=true at le
    rw [get i hi,get j hj] at le
    have ne : v ⟨i,hi⟩ ≠ v ⟨j,hj⟩ := fun e => by
      have eq := congrArg Fin.val (inj e); dsimp at eq; subst j; omega
    simp [cmp,val,hi,hj] at le
    simpa using (realize ⟨i,hi⟩ ⟨j,hj⟩).mp (by omega)
  have layers (i j : Nat) (hi : i<M) (hj : j<M) (le : rank i≤rank j) :
      D.layer (phase hL i)≤D.layer (phase hL j) := by
    by_cases eq : rank i=rank j
    · have h : i=j := by
        have h' := get i hi; simp only [eq,get j hj] at h'; exact h'.symm
      simp [h]
    · obtain ⟨_,p⟩ := order i j hi hj (by omega); omega
  let up := D.sign (phase hL center)
  let openBase (i : Nat) := if up then decide (rank i < M-M/2) else decide (M/2≤rank i)
  let op (i : Nat) := openBase (i%M)
  have sum : (List.range M).countP op=M-M/2 := by
    have count := perm.symm.countP_congr (p := op) (p' := openBase) (by
      intro k hk; simp only [List.mem_range] at hk; simp [op,Nat.mod_eq_of_lt hk])
    rw [count]
    cases flag : up
    · have small := count_index xs nd (M/2) (by omega)
      have compl := List.length_eq_countP_add_countP (p := fun x => decide (rank x<M/2)) (l := xs)
      simp only [openBase,flag,Bool.false_eq_true,↓reduceIte]
      simp only [rank,decide_eq_true_eq,Nat.not_lt] at compl; dsimp [rank]; omega
    · simpa [openBase,flag,rank] using count_index xs nd (M-M/2) (by omega)
  refine ⟨up,op,fun j => by simp [op],by rw [balance_count,sum]; omega,?_,⟨_,rfl⟩⟩
  intro i j lt oi cj
  let x := i%M
  let y := j%M
  have hx : x<M := Nat.mod_lt _ hM
  have hy : y<M := Nat.mod_lt _ hM
  change openBase x=true at oi; change openBase y=false at cj
  obtain ⟨k,hk⟩ := div
  let f (n : Nat) : Int := k*(n/M:Nat)
  have restore (n : Nat) : (n%M:Nat)+(L:Int)*f n=(n:Int) := by
    have eq := Nat.mod_add_div n M
    change ((n%M:Nat):Int) + L*((k:Int)*((n/M:Nat):Int))=n
    rw [← Int.mul_assoc,← Int.natCast_mul,← hk,← Int.natCast_mul,← Int.natCast_add,eq]
  have le : f i ≤ f j := by
    have h : i/M≤j/M := Nat.div_le_div_right (Nat.le_of_lt lt)
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [← restore i,← restore j]
  apply lift_order D hL up (x:Int) (y:Int) _ _ le
  · cases flag : up <;> simp [openBase,flag] at oi cj <;> simp [InDirection] <;> apply order <;> omega
  · intro eq
    right
    have mid : D.layer (phase hL y)=D.layer (phase hL center) := by
      cases flag : up <;> simp [openBase,flag] at oi cj
      · have p := layers y center hy cm (by omega)
        have q := layers center x cm hx (by omega)
        omega
      · have p := layers x center hx cm (by omega)
        have q := layers center y cm hy (by omega)
        omega
    exact D.sign_const _ _ mid


def LayeredDrift.Realizes {L N : Nat} (D : LayeredDrift L) (a : Fin N → Int) :=
  ∀ i j, a i<a j ↔ D.LayeredLt i.val j.val

private def TimeEdge {L} (D : LayeredDrift L) (up : Bool) (x y : Nat) :=
  (x<y ∧ InDirection D up x y) ∨ (y<x ∧ InDirection D up y x)

private theorem median_matching {L M} (hL : 0<L) (hM : 0<M) (div : L ∣ M) (D : LayeredDrift L) :
    ∃ up, ∃ c : Fin L, D.sign c=up ∧ ∃ b : Nat, b<M ∧
      Matched (fun j => b+M%2≤j ∧ j<b+M) (TimeEdge D up) := by
  obtain ⟨up,op,per,sum,order,c,hc⟩ := median_word D hL hM div
  obtain ⟨b,hb,m,hm⟩ := rotate_matching hM op per sum
  refine ⟨up,c,hc,b,hb,m,fun x hx => ?_⟩
  obtain ⟨lands,inv,edge⟩ := hm x hx
  refine ⟨lands,inv,?_⟩
  rcases edge with ⟨lt,po,pc⟩|⟨lt,po,pc⟩
  · exact .inl ⟨lt,order _ _ lt po pc⟩
  · exact .inr ⟨lt,order _ _ lt po pc⟩

private theorem window_of_matched {r L} (hL : 0<L) (D : LayeredDrift L)
    (a : Fin (L+2*r) → Int) (realize : D.Realizes a) (t : Nat) (up : Bool)
    (match' : Matched (fun j => t≤j ∧ j<t+2*r) (TimeEdge D up)) :
    ∃ s : Nat, ∃ h : s+2*r≤L+2*r, IsGoodWindow (window a r s h) := by
  let s := t%L
  have bound : s<L := Nat.mod_lt _ hL
  let w := window a r s (by omega)
  let pos (i : Fin (2*r)) := t+i.val
  have inside (i : Fin (2*r)) : t≤pos i ∧ pos i<t+2*r := by dsimp [pos]; omega
  obtain ⟨m,hm⟩ := match'
  let mate (i : Fin (2*r)) : Fin (2*r) := ⟨m (pos i)-t,by have := (hm _ (inside i)).1; omega⟩
  have image (i) : pos (mate i)=m (pos i) := by have h := (hm _ (inside i)).1.1; change t+(m (pos i)-t)=m (pos i); omega
  have inv (i) : mate (mate i)=i := Fin.ext (by simp [mate,image,(hm _ (inside i)).2.1,pos])
  have ne (i) : mate i≠i := by
    intro eq; have im := image i; rw [eq] at im
    have ed := (hm _ (inside i)).2.2
    unfold TimeEdge at ed; omega
  let R (x y : Int) := if up then x<y else y<x
  have edge (i j) (e : InDirection D up (pos i) (pos j)) : R (w i) (w j) := by
    let k : Int := -((t/L:Nat):Int)
    have move (i) : (pos i:Int)+(L:Int)*k=(s+i.val:Nat) := by
      have recEq := Nat.mod_add_div t L
      have prod : (L:Int)*((t/L:Nat):Int)=(L*(t/L):Nat) := by simp
      change ((t+i.val:Nat):Int)+(L:Int)* -((t/L:Nat):Int)=((t%L+i.val:Nat):Int)
      rw [Int.mul_neg,prod]; omega
    have h := lift_order D hL up (pos i) (pos j) k k (Int.le_refl _) e (fun _ => .inl rfl)
    rw [move,move] at h
    cases b : up <;> simp [InDirection,b] at h <;> simp [R,b,w,window] <;> exact (realize _ _).mpr h
  have p : PairInvolution R w := by
    refine ⟨mate,fun i => ⟨inv i,ne i,fun lt => ?_⟩⟩
    have ed := (hm _ (inside i)).2.2
    rw [← image i] at ed
    rcases ed with ⟨_,e⟩|⟨h,_⟩
    · exact edge _ _ e
    · change i.val<(mate i).val at lt; dsimp [pos] at h; omega
  refine ⟨s,by omega,?_⟩
  apply (good_iff_pairInvolution _).mpr
  cases b : up
  · exact .inr (by simpa [R,b,w] using p)
  · exact .inl (by simpa [R,b,w] using p)

theorem layered_drift_good_of_divides {r L : Nat} (hr : 2≤r) (hL : 1≤L)
    (div : L ∣ 2*r ∨ L ∣ (2*r+1)) (D : LayeredDrift L)
    (a : Fin (L+2*r) → Int) (realize : D.Realizes a) :
    ∃ s : Nat, ∃ h : s+2*r≤L+2*r, IsGoodWindow (window a r s h) := by
  rcases div with h|h
  · obtain ⟨up,_,_,b,_,m⟩ := median_matching hL (show 0<2*r by omega) h D
    apply window_of_matched hL D a realize b up
    simpa only [show 2*r%2=0 by omega,Nat.add_zero] using m
  · obtain ⟨up,_,_,b,_,m⟩ := median_matching hL (show 0<2*r+1 by omega) h D
    apply window_of_matched hL D a realize (b+1) up
    simpa only [show (2*r+1)%2=1 by omega,show b+(2*r+1)=b+1+2*r by omega] using m

theorem uniform_drift_good_of_divides_pred {r L : Nat} (hr : 2≤r) (hL : 1≤L)
    (div : L ∣ (2*r-1)) (D : LayeredDrift L) (uniform : ∀ i j, D.sign i=D.sign j)
    (a : Fin (L+2*r) → Int) (realize : D.Realizes a) :
    ∃ s : Nat, ∃ h : s+2*r≤L+2*r, IsGoodWindow (window a r s h) := by
  let M := 2*r-1
  have pos : 0<M := by dsimp [M]; omega
  obtain ⟨up,c,sg,b,hb,m⟩ := median_matching hL pos div D
  apply window_of_matched hL D a realize b up
  have last : InDirection D up b (b+M:Nat) := by
    obtain ⟨k,hk⟩ := div
    have e : (M:Int)=(L:Int)*k := by exact_mod_cast hk
    have sf := (uniform (phase hL b) c).trans sg
    have positive : 0<(L:Int)*k := by rw [← e]; omega
    simp only [Int.natCast_add,e]
    cases flag : up <;> simp only [InDirection,↓reduceIte,Bool.false_eq_true] <;> refine ⟨hL,?_⟩ <;>
      simp only [shift_phase,shift_height,sf,flag,signed,↓reduceIte,Bool.false_eq_true] <;> exact .inr ⟨True.intro,.inl (by omega)⟩
  have ends : Matched (fun x => x=b ∨ x=b+M) (TimeEdge D up) := by
    refine ⟨fun x => if x=b then b+M else b,fun x hx => ?_⟩
    have lt : b<b+M := by omega
    have simpLast : InDirection D up (b:Int) ((b:Int)+M) := by simpa using last
    rcases hx with e|e <;> subst x <;> simp [TimeEdge,show M≠0 by omega,lt,simpLast]
  have one : M%2=1 := by dsimp [M]; omega
  apply matched_union ends m
  · intro x hx hy; omega
  · intro x; dsimp [M] at *; omega

theorem no_periodic_avoiding_of_divides {r L : Nat} (hr : 2 ≤ r) (hL : 1 ≤ L)
    (hdiv : L ∣ 2*r ∨ L ∣ (2*r + 1)) (a : Nat → Int)
    (inj : Function.Injective a) (per : LocalPeriodic r L a) :
    ∃ s : Nat, IsGoodWindow (fun i : Fin (2*r) => a (s + i.val)) := by
  obtain ⟨D,agree⟩ := closed_walk_layered_normal_form hL a inj per
  obtain ⟨v,vi,vr⟩ := layered_drift_realizes_slice hL D 0 (L+2*r)
  obtain ⟨s,hs,good⟩ := layered_drift_good_of_divides hr hL hdiv D v (by intro i j; simpa using vr i j)
  let w := window v r s hs
  have cmp (i j : Fin (2*r)) (lt : i<j) : a (s+i.val)<a (s+j.val) ↔ w i<w j := by
    have := agree (s+i.val) (s+j.val) (by change i.val<j.val at lt; omega) (by omega)
    have eq := vr ⟨s+i.val,by omega⟩ ⟨s+j.val,by omega⟩
    dsimp only [w,window]; simpa using this.trans (by simpa using eq.symm)
  refine ⟨s,(good_iff_pairInvolution _).mpr ?_⟩
  rcases (good_iff_pairInvolution _).mp good with ⟨m,hm⟩|⟨m,hm⟩
  · exact .inl ⟨m,fun i => ⟨(hm i).1,(hm i).2.1,fun lt => (cmp _ _ lt).mpr ((hm i).2.2 lt)⟩⟩
  · refine .inr ⟨m,fun i => ⟨(hm i).1,(hm i).2.1,fun lt => ?_⟩⟩
    have h : w (m i)<w i := (hm i).2.2 lt
    have ne : a (s+i.val)≠a (s+(m i).val) := fun e => by
      have := inj e; change i.val<(m i).val at lt; omega
    have := cmp _ _ lt
    change a (s+(m i).val)<a (s+i.val); omega


#print axioms one_layer_no_asc_example
#print axioms double_empty_run_reduces
#print axioms internal_exposure_dichotomy
#print axioms two_increasing_chains_adjacent_good
#print axioms two_decreasing_chains_adjacent_good
#print axioms uniform_drift_good_of_period_le_add_two
#print axioms negative_drift_good_of_period_le_add_two
#print axioms layered_drift_realizes_slice
#print axioms closed_walk_layered_normal_form
#print axioms layered_drift_good_of_divides
#print axioms uniform_drift_good_of_divides_pred
#print axioms no_periodic_avoiding_of_divides

#print axioms stack_matching

#print axioms least_witness

#print axioms layer_trans

#print axioms layer_irrefl

#print axioms count_strict

#print axioms signed_add

#print axioms signed_twice

#print axioms int_minimum

end TightPairings
