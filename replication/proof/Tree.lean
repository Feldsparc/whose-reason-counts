import Std

/- Decision-tree lower bound. Restrict replies to loss, bottom and top.
   A full-alphabet policy restricts to such histories. Stopped leaves
   can be padded with arbitrary legal queries, retaining their output. -/
namespace Necessity

abbrev Reply := Option Bool
abbrev History := List (Nat × Reply)
abbrev Policy := History → Nat
abbrev World := Nat → Bool

def trace (pi : Policy) (answer : Nat → Reply) (h : History) : Nat → History
  | 0 => []
  | n+1 =>
    let row := (pi h, answer (pi h))
    row :: trace pi answer (h ++ [row]) n

-- Operational semantics. No access by pi to w. Errors are charged on
-- the actual query at each node. A trace is read in chronological order.
def wrong (w : World) (q : Nat) (r : Reply) : Nat :=
  match r with
  | none => 0
  | some b => if b = w q then 0 else 1

def faults (w : World) (z : History) :=
  (z.map (fun row => wrong w row.1 row.2)).sum
def losses (z : History) :=
  (z.map (fun row => if row.2 = none then 1 else 0)).sum

def follows (pi : Policy) (h : History) (z : History) : Prop :=
  match z with
  | [] => True
  | (q,r)::tail => q = pi h ∧ follows pi (h ++ [(q,r)]) tail

-- Feed only the precomputed replies to an online policy, re-querying
-- at each step. If a requested ID ever deviates, the histories differ.
def online (pi : Policy) (h : History) : List Reply → History
  | [] => []
  | r::rs =>
    let row := (pi h,r)
    row :: online pi (h ++ [row]) rs

theorem same_path (pi : Policy) (z h : History) (valid : follows pi h z) :
    online pi h (z.map Prod.snd) = z := by
  induction z generalizing h with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨q,r⟩ := row
    rw [follows] at valid
    obtain ⟨eq, rest⟩ := valid
    subst q
    simp only [List.map_cons, online]
    rw [ih _ rest]

theorem segment (pi : Policy) (ans : Nat → Reply) (h : History) (k : Nat) :
    follows pi h (trace pi ans h k) ∧ (trace pi ans h k).length = k := by
  induction k generalizing h with
  | zero => simp [trace, follows]
  | succ k ih =>
    simp only [trace, follows, List.length_cons]
    exact ⟨⟨True.intro, (ih _).1⟩, congrArg Nat.succ (ih _).2⟩

theorem concatenate (pi : Policy) (h a b : History)
    (x : follows pi h a) (y : follows pi (h++a) b) :
    follows pi h (a++b) := by
  induction a generalizing h with
  | nil => simpa using y
  | cons row a ih =>
    obtain ⟨q,r⟩ := row
    rw [follows] at x
    rw [List.cons_append, follows]
    exact ⟨x.1, ih _ x.2 (by simpa using y)⟩

def honest (w : World) (q : Nat) : Reply := some (w q)
def erase (_ : Nat) : Reply := none

theorem blank (pi : Policy) (h : History) (k : Nat) (w : World) :
    losses (trace pi erase h k) = k ∧ faults w (trace pi erase h k) = 0 := by
  unfold losses faults
  induction k generalizing h with
  | zero => simp [trace]
  | succ k ih =>
    simp only [trace, List.map_cons, List.sum_cons]
    specialize ih (h ++ [(pi h, erase (pi h))])
    rw [ih.1, ih.2]
    simp [erase, wrong, Nat.add_comm]

theorem truthful (pi : Policy) (h : History) (k : Nat) (w : World) :
    losses (trace pi (honest w) h k) = 0 ∧
    faults w (trace pi (honest w) h k) = 0 := by
  unfold losses faults
  induction k generalizing h with
  | zero => simp [trace]
  | succ k ih =>
    simp only [trace, List.map_cons, List.sum_cons]
    specialize ih (h ++ [(pi h, honest w (pi h))])
    rw [ih.1, ih.2]
    simp [honest, wrong]

theorem at_most_length (w : World) (z : History) : faults w z ≤ z.length := by
  unfold faults
  induction z with
  | nil => simp
  | cons row z ih =>
    obtain ⟨q,r⟩ := row
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h : wrong w q r ≤ 1 := by cases r <;> simp [wrong] <;> split <;> omega
    omega

def high : World := fun _ => true
def lowered (hit : Nat → Bool) : World := fun q => !(hit q)
def degree (hit : Nat → Bool) (ids : List Nat) :=
  (ids.map (fun q => if hit q then 1 else 0)).sum

theorem prefix_errors (pi : Policy) (h : History) (k : Nat) (hit : Nat → Bool) :
    faults (lowered hit) (trace pi (honest high) h k) =
    degree hit ((trace pi (honest high) h k).map Prod.fst) := by
  unfold faults degree
  induction k generalizing h with
  | zero => simp [trace]
  | succ k ih =>
    simp only [trace, List.map_cons, List.sum_cons]
    rw [ih (h ++ [(pi h, honest high (pi h))])]
    cases he : hit (pi h) <;> simp [honest, high, lowered, wrong, he]

-- a = C(t+1)-1. For each sequence of a legal IDs, coverage minimality
-- supplies a hit predicate for some actual minimal field.
theorem shared_transcript (pi : Policy) (a t e : Nat)
    (field : (Nat → Bool) → Prop)
    (deficient : ∀ ids : List Nat, ids.length = a →
      ∃ hit, field hit ∧ degree hit ids ≤ t) :
    ∃ (hit : Nat → Bool) (z : History), field hit ∧ z.length = e+a+t ∧
      online pi [] (z.map Prod.snd) = z ∧ losses z = e ∧
      faults high z ≤ t ∧ faults (lowered hit) z ≤ t := by
  let u := trace pi erase [] e
  let v := trace pi (honest high) u a
  have hu : follows pi [] u ∧ u.length = e := segment pi erase [] e
  have hv : follows pi u v ∧ v.length = a := segment pi (honest high) u a
  obtain ⟨hit, ok, few⟩ := deficient (v.map Prod.fst) (by simp [hv.2])
  let w := trace pi (honest (lowered hit)) (u++v) t
  have hw : follows pi (u++v) w ∧ w.length = t :=
    segment pi (honest (lowered hit)) (u++v) t
  have uv : follows pi [] (u++v) := concatenate pi [] u v hu.1 (by simpa using hv.1)
  have valid := concatenate pi [] (u++v) w uv (by simpa using hw.1)
  have bu : losses u = e ∧ faults high u = 0 := blank pi [] e high
  have bu' : faults (lowered hit) u = 0 := (blank pi [] e (lowered hit)).2
  have bv : losses v = 0 ∧ faults high v = 0 := truthful pi u a high
  have bv' : faults (lowered hit) v ≤ t := by
    exact Nat.le_trans (Nat.le_of_eq (prefix_errors pi u a hit)) few
  have bw : losses w = 0 ∧ faults (lowered hit) w = 0 :=
    truthful pi (u++v) t (lowered hit)
  have bw' := at_most_length high w
  have addErr (r : World) (x y : History) :
      faults r (x++y) = faults r x + faults r y := by simp [faults]
  have addLoss (x y : History) : losses (x++y) = losses x + losses y := by simp [losses]
  refine ⟨hit, u++v++w, ok, ?_, same_path pi _ [] valid, ?_, ?_, ?_⟩
  · simp [hu.2,hv.2,hw.2,Nat.add_assoc]
  · simp only [addLoss,bu.1,bv.1,bw.1]; omega
  · simp only [addErr,bu.2,bv.2]; omega
  · simp only [addErr,bu',bw.2]; omega


-- Same query ID on every call, conflicting reports in the two segments.
-- Each world incurs exactly one error. A query can also be lost first.
def repeated : History := [(0,none), (0,some true), (0,some false)]

theorem repeated_id :
    online (fun _ => 0) [] (repeated.map Prod.snd) = repeated ∧
    losses repeated = 1 ∧ faults high repeated = 1 ∧
    faults (lowered (fun _ => true)) repeated = 1 := by decide

-- The same-path proof needs no distinctness premise. In particular a
-- report in the suffix is charged even if its ID also occurred earlier.
theorem repeated_accounting (w : World) (x y : History) :
    faults w (x++y) = faults w x + faults w y ∧
    losses (x++y) = losses x + losses y := by
  simp [faults, losses]

end Necessity
