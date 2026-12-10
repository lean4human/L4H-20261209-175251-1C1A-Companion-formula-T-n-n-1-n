import Target

private abbrev Walks (n : ℕ) (v : Fin n) :=
  {x : Fin (n + 2) → Fin n // a396659_isCollisionWalk n (n + 1) v x}

private abbrev FixedPerm (n : ℕ) (v : Fin n) (hn : 1 ≤ n) :=
  {p : Equiv.Perm (Fin n) // p ⟨0, by omega⟩ = v}

private def shortIndex {n : ℕ} (i : Fin n) : Fin (n + 2) :=
  ⟨i.val, by omega⟩

private def walkPrefix {n : ℕ} (x : Fin (n + 2) → Fin n) : Fin n → Fin n :=
  fun i => x (shortIndex i)

private def extend {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    Fin (n + 2) → Fin n := fun m =>
  if hm : m.val < n then p ⟨m.val, hm⟩
  else if m.val = n then p i
  else if hi : i.val + 1 < n then p ⟨i.val + 1, hi⟩ else p i

private theorem extend_prefix {n : ℕ} (p : Fin n → Fin n) (i k : Fin n) :
    extend p i (shortIndex k) = p k := by
  simp [extend, shortIndex, k.isLt]

private theorem extend_penultimate {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    extend p i ⟨n, by omega⟩ = p i := by
  simp [extend]

private theorem extend_last {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    extend p i ⟨n + 1, by omega⟩ = extend p i ⟨i.val + 1, by omega⟩ := by
  by_cases h : i.val + 1 < n
  · simp [extend, h]
  · have heq : i.val + 1 = n := by omega
    simp [extend, h, heq]

private theorem extend_isWalk {n : ℕ} {v : Fin n} (hn : 1 ≤ n)
    (p : FixedPerm n v hn) (i : Fin n) :
    a396659_isCollisionWalk n (n + 1) v (extend p.val i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := extend_prefix p.val i (⟨0, by omega⟩ : Fin n)
    exact h.trans p.property
  · intro a b ha hb e
    have ha' : a.val < n := by omega
    have hb' : b.val < n := by omega
    have h₁ : extend p.val i (shortIndex ⟨a.val, ha'⟩) =
        extend p.val i (shortIndex ⟨b.val, hb'⟩) := congrArg Prod.fst e
    rw [extend_prefix, extend_prefix] at h₁
    exact Fin.ext (congrArg (fun k : Fin n => k.val) (p.val.injective h₁))
  · let a : Fin (n + 1) := ⟨i.val, by omega⟩
    let b : Fin (n + 1) := ⟨n, by omega⟩
    refine ⟨a, b, ?_, rfl, ?_⟩
    · exact i.isLt
    · apply Prod.ext
      · change extend p.val i (shortIndex i) = extend p.val i ⟨n, by omega⟩
        rw [extend_prefix, extend_penultimate]
      · exact (extend_last p.val i).symm
  · intro y
    obtain ⟨k, hk⟩ := p.val.surjective y
    exact ⟨shortIndex k, (extend_prefix p.val i k).trans hk⟩

private theorem collision_tail {n : ℕ} {v : Fin n} (x : Walks n v) :
    ∃ q : Fin n,
      x.val ⟨n, by omega⟩ = x.val (shortIndex q) ∧
      x.val ⟨n + 1, by omega⟩ = x.val ⟨q.val + 1, by omega⟩ := by
  obtain ⟨a, b, hab, hb, heq⟩ := x.property.2.2.1
  have hb' : b.val = n := by omega
  have ha : a.val < n := by omega
  refine ⟨⟨a.val, ha⟩, ?_, ?_⟩
  · have h := congrArg Prod.fst heq
    change x.val a.castSucc = x.val b.castSucc at h
    have hbcast : b.castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext hb'
    rw [hbcast] at h
    exact h.symm
  · have h := congrArg Prod.snd heq
    change x.val a.succ = x.val b.succ at h
    have hbcast : b.succ = (⟨n + 1, by omega⟩ : Fin (n + 2)) := Fin.ext (by change b.val + 1 = n + 1; omega)
    rw [hbcast] at h
    exact h.symm

private theorem prefix_surjective {n : ℕ} {v : Fin n} (x : Walks n v)
    (q : Fin n)
    (hq : x.val ⟨n, by omega⟩ = x.val (shortIndex q))
    (hq' : x.val ⟨n + 1, by omega⟩ = x.val ⟨q.val + 1, by omega⟩) :
    Function.Surjective (walkPrefix x.val) := by
  intro y
  obtain ⟨m, hm⟩ := x.property.2.2.2 y
  by_cases hmn : m.val < n
  · refine ⟨⟨m.val, hmn⟩, ?_⟩
    exact hm
  · by_cases hmn' : m.val = n
    · have heq : m = (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext hmn'
      rw [heq, hq] at hm
      exact ⟨q, hm⟩
    · have heq : m = (⟨n + 1, by omega⟩ : Fin (n + 2)) := Fin.ext (by
        change m.val = n + 1
        have := m.isLt
        omega)
      rw [heq, hq'] at hm
      by_cases h : q.val + 1 < n
      · exact ⟨⟨q.val + 1, h⟩, hm⟩
      · have hqeq : (⟨q.val + 1, by omega⟩ : Fin (n + 2)) =
            (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext (by
          change q.val + 1 = n
          have := q.isLt
          omega)
        rw [hqeq, hq] at hm
        exact ⟨q, hm⟩

private def toWalk {n : ℕ} {v : Fin n} {hn : 1 ≤ n}
    (z : FixedPerm n v hn × Fin n) : Walks n v :=
  ⟨extend z.1.val z.2, extend_isWalk hn z.1 z.2⟩

private theorem toWalk_injective {n : ℕ} {v : Fin n} {hn : 1 ≤ n} :
    Function.Injective (@toWalk n v hn) := by
  intro a b h
  have hp : a.1.val = b.1.val := by
    apply Equiv.ext
    intro k
    have h' := congrArg (fun w : Walks n v => w.val (shortIndex k)) h
    change extend a.1.val a.2 (shortIndex k) = extend b.1.val b.2 (shortIndex k) at h'
    simpa only [extend_prefix] using h'
  have hi := congrArg (fun w : Walks n v => w.val ⟨n, by omega⟩) h
  change extend a.1.val a.2 ⟨n, by omega⟩ = extend b.1.val b.2 ⟨n, by omega⟩ at hi
  rw [extend_penultimate, extend_penultimate, hp] at hi
  exact Prod.ext (Subtype.ext hp) (b.1.val.injective hi)

private theorem toWalk_surjective {n : ℕ} {v : Fin n} {hn : 1 ≤ n} :
    Function.Surjective (@toWalk n v hn) := by
  intro x
  obtain ⟨q, hq, hq'⟩ := collision_tail x
  have hs := prefix_surjective x q hq hq'
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective (walkPrefix x.val)
    ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hp : p ⟨0, by omega⟩ = v := x.property.1
  refine ⟨(⟨p, hp⟩, q), Subtype.ext ?_⟩
  funext m
  change extend p q m = x.val m
  by_cases hmn : m.val < n
  · let k : Fin n := ⟨m.val, hmn⟩
    have heq : m = shortIndex k := Fin.ext rfl
    rw [heq, extend_prefix]
    rfl
  · by_cases hmn' : m.val = n
    · have heq : m = (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext hmn'
      rw [heq, extend_penultimate, hq]
      rfl
    · have heq : m = (⟨n + 1, by omega⟩ : Fin (n + 2)) := Fin.ext (by
        change m.val = n + 1
        have := m.isLt
        omega)
      rw [heq, extend_last, hq']
      by_cases h : q.val + 1 < n
      · let k : Fin n := ⟨q.val + 1, h⟩
        have heq' : (⟨q.val + 1, by omega⟩ : Fin (n + 2)) = shortIndex k := Fin.ext rfl
        rw [heq', extend_prefix]
        rfl
      · have heq' : (⟨q.val + 1, by omega⟩ : Fin (n + 2)) =
            (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext (by
          change q.val + 1 = n
          have := q.isLt
          omega)
        rw [heq', extend_penultimate, hq]
        rfl

-- Swapping the fixed start with the freely chosen label gives an unrestricted permutation.
private def pairToPerm {n : ℕ} {v : Fin n} {hn : 1 ≤ n}
    (z : FixedPerm n v hn × Fin n) : Equiv.Perm (Fin n) :=
  z.1.val.trans (Equiv.swap v z.2)

private theorem pairToPerm_bijective {n : ℕ} {v : Fin n} {hn : 1 ≤ n} :
    Function.Bijective (@pairToPerm n v hn) := by
  constructor
  · intro a b h
    let z : Fin n := ⟨0, by omega⟩
    have hi : a.2 = b.2 := by
      have h' := congrArg (fun p : Equiv.Perm (Fin n) => p z) h
      simpa [pairToPerm, z, a.1.property, b.1.property] using h'
    have hp : a.1.val = b.1.val := by
      apply Equiv.ext
      intro k
      have h' := congrArg (fun p : Equiv.Perm (Fin n) => p k) h
      change Equiv.swap v a.2 (a.1.val k) = Equiv.swap v b.2 (b.1.val k) at h'
      rw [hi] at h'
      exact (Equiv.swap v b.2).injective h'
    exact Prod.ext (Subtype.ext hp) hi
  · intro p
    let z : Fin n := ⟨0, by omega⟩
    let i := p z
    let q := p.trans (Equiv.swap v i)
    have hq : q z = v := by simp [q, i]
    refine ⟨(⟨q, hq⟩, i), ?_⟩
    ext k
    simp [pairToPerm, q]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn v
  let e : (FixedPerm n v hn × Fin n) ≃ Walks n v :=
    Equiv.ofBijective toWalk ⟨toWalk_injective, toWalk_surjective⟩
  let f : (FixedPerm n v hn × Fin n) ≃ Equiv.Perm (Fin n) :=
    Equiv.ofBijective pairToPerm pairToPerm_bijective
  unfold a396659_T
  calc
    Nat.card (Walks n v) = Nat.card (Equiv.Perm (Fin n)) := Nat.card_congr (e.symm.trans f)
    _ = n.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
