import LeakyBucket.Core

/-! # How many requests can be allowed in a window of time?

At most `capacity + elapsed * leakRate`.

The idea: each allowed request needs a free slot in the bucket, and a slot is either
free at the start or freed later by the leak.
-/

namespace LeakyBucket

-- Process the requests one at a time and count how many were allowed.
-- Each request is represented by its timestamp.
def countAllowed (c : BucketConfiguration) (s : BucketState) : List Nat → Nat
  | [] => 0
  | now :: later =>
    let result := processRequest c now s
    (if result.isAllowed then 1 else 0) + countAllowed c result.newState later

-- The bound is tight: here it is 2 + 3 * 1 = 5, and exactly 5 requests are allowed.
example : countAllowed { capacity := 2, leakRate := 1 } { level := 0, lastUpdate := 0 }
    [0, 0, 0, 1, 1, 2, 2, 3, 3] = 5 := by
  decide

/-! ## What happens in one step -/

-- An allowed request counts as one, and the next requests see the updated bucket
theorem countAllowed_cons_allowed (c : BucketConfiguration) (s : BucketState) (now : Nat) (later : List Nat)
    (hAllowed : s.levelAfterLeak c now < c.capacity) :
    countAllowed c s (now :: later) =
      1 + countAllowed c { level := s.levelAfterLeak c now + 1,
                           lastUpdate := max now s.lastUpdate } later := by
  simp only [countAllowed, processRequest, processRequest.nextLevel,
    if_pos hAllowed, if_true]

-- A denied request counts as zero, and the next requests see the same bucket
theorem countAllowed_cons_denied (c : BucketConfiguration) (s : BucketState) (now : Nat) (later : List Nat)
    (hDenied : ¬ s.levelAfterLeak c now < c.capacity) :
    countAllowed c s (now :: later) = countAllowed c s later := by
  simp only [countAllowed, processRequest, processRequest.nextLevel,
    if_neg hDenied, Bool.false_eq_true, if_false, Nat.zero_add]

-- The leak removes at most (elapsed * leakRate) units from the bucket
theorem level_le_levelAfterLeak_add_leaked (c : BucketConfiguration) (now : Nat) (s : BucketState) :
    s.level ≤ s.levelAfterLeak c now + (now - s.lastUpdate) * c.leakRate := by
  unfold BucketState.levelAfterLeak
  split
  case isTrue h_can_leak =>
    -- Case: levelAfterLeak = s.level - leaked
    -- Adding back what leaked gives exactly the original level
    exact Nat.le_of_eq (Nat.sub_add_cancel h_can_leak).symm
  case isFalse h_drained =>
    -- Case: levelAfterLeak = 0
    -- The bucket is empty because the level was smaller than the leak
    rw [Nat.zero_add]
    exact Nat.le_of_lt (Nat.lt_of_not_le h_drained)

/-! ## Window Properties -/

-- Allowed requests plus what was already in the bucket fit in the capacity plus the leak.
-- We prove it by induction on the list of requests.
theorem countAllowed_add_level_le (c : BucketConfiguration) (s : BucketState) (stop : Nat) (requests : List Nat)
    (hLevelValid : s.level ≤ c.capacity)
    (hBeforeStop : ∀ t ∈ requests, t ≤ stop) :
    countAllowed c s requests + s.level ≤ c.capacity + (stop - s.lastUpdate) * c.leakRate := by
  induction requests generalizing s with
  | nil =>
    -- No requests: only the current level remains, and it is within the capacity
    calc countAllowed c s [] + s.level
      _ = s.level    := Nat.zero_add s.level
      _ ≤ c.capacity := hLevelValid
      _ ≤ c.capacity + (stop - s.lastUpdate) * c.leakRate := Nat.le_add_right _ _

  | cons now later ih =>
    have hLaterBeforeStop : ∀ t ∈ later, t ≤ stop :=
      fun t ht => hBeforeStop t (List.mem_cons_of_mem now ht)

    by_cases hAllowed : s.levelAfterLeak c now < c.capacity
    case neg =>
      -- Case: Denied. Nothing was counted and the bucket is the same
      rw [countAllowed_cons_denied c s now later hAllowed]
      exact ih s hLevelValid hLaterBeforeStop

    case pos =>
      -- Case: Allowed. Name the values we need to talk about
      let time        := max now s.lastUpdate
      let afterLeak   := s.levelAfterLeak c now
      let newState    : BucketState := { level := afterLeak + 1, lastUpdate := time }
      let count       := countAllowed c newState later
      let leakedNow   := (time - s.lastUpdate) * c.leakRate
      let leakedLater := (stop - time) * c.leakRate

      have hNowBeforeStop : now ≤ stop := hBeforeStop now List.mem_cons_self

      -- The property already holds for the next requests, starting from the updated bucket
      have hLater : count + (afterLeak + 1) ≤ c.capacity + leakedLater :=
        ih newState hAllowed hLaterBeforeStop

      have hLeak : s.level ≤ afterLeak + leakedNow := by
        have hSame : time - s.lastUpdate = now - s.lastUpdate := by omega
        show s.level ≤ afterLeak + (time - s.lastUpdate) * c.leakRate
        rw [hSame]
        exact level_le_levelAfterLeak_add_leaked c now s

      -- Leaking until 'time', and then until 'stop', is the same as leaking all at once.
      -- If the bucket was updated after 'stop', nothing leaks and both sides are zero.
      have hLeakSplit : leakedLater + leakedNow = (stop - s.lastUpdate) * c.leakRate := by
        show (stop - time) * c.leakRate + (time - s.lastUpdate) * c.leakRate = _
        have hElapsedSplit : (stop - time) + (time - s.lastUpdate) = stop - s.lastUpdate := by omega
        rw [← Nat.add_mul, hElapsedSplit]

      rw [countAllowed_cons_allowed c s now later hAllowed]
      calc 1 + count + s.level
        -- The old level is at most what stayed in the bucket plus what leaked
        _ ≤ 1 + count + (afterLeak + leakedNow)     := Nat.add_le_add_left hLeak _
        -- Only reordering the sum: the allowed request is the +1 in the new level
        _ = count + (afterLeak + 1) + leakedNow     := by omega
        -- Use the property for the next requests
        _ ≤ c.capacity + leakedLater + leakedNow    := Nat.add_le_add_right hLater _
        _ = c.capacity + (leakedLater + leakedNow)  := Nat.add_assoc _ _ _
        _ = c.capacity + (stop - s.lastUpdate) * c.leakRate := by rw [hLeakSplit]

-- In any window of time, at most capacity + elapsed * leakRate requests are allowed.
-- The timestamps can be in any order, as long as they are inside the window.
theorem countAllowed_le_capacity_add_leak (c : BucketConfiguration) (s : BucketState)
    (start stop : Nat) (requests : List Nat)
    (hInWindow : ∀ t ∈ requests, start ≤ t ∧ t ≤ stop) :
    countAllowed c s requests ≤ c.capacity + (stop - start) * c.leakRate := by
  induction requests with
  | nil => exact Nat.zero_le _

  | cons now later ih =>
    have hLaterInWindow : ∀ t ∈ later, start ≤ t ∧ t ≤ stop :=
      fun t ht => hInWindow t (List.mem_cons_of_mem now ht)

    by_cases hAllowed : s.levelAfterLeak c now < c.capacity
    case neg =>
      -- Case: Denied. Look for the first allowed request in the rest of the list
      rw [countAllowed_cons_denied c s now later hAllowed]
      exact ih hLaterInWindow

    case pos =>
      -- Case: This is the first allowed request. From now on, use the previous theorem
      let time     := max now s.lastUpdate
      let newState : BucketState := { level := s.levelAfterLeak c now + 1, lastUpdate := time }
      let count    := countAllowed c newState later

      have hNow : start ≤ now ∧ now ≤ stop := hInWindow now List.mem_cons_self

      have hLater : count + newState.level ≤ c.capacity + (stop - time) * c.leakRate :=
        countAllowed_add_level_le c newState stop later hAllowed
          (fun t ht => (hLaterInWindow t ht).right)

      -- The window that starts at this request is not longer than the whole window
      have hShorter : stop - time ≤ stop - start :=
        Nat.sub_le_sub_left (Nat.le_trans hNow.left (Nat.le_max_left now s.lastUpdate)) stop

      rw [countAllowed_cons_allowed c s now later hAllowed]
      calc 1 + count
        _ = count + 1              := Nat.add_comm 1 count
        -- The new level is at least one, because this request is in the bucket
        _ ≤ count + newState.level := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) count
        _ ≤ c.capacity + (stop - time) * c.leakRate  := hLater
        _ ≤ c.capacity + (stop - start) * c.leakRate :=
              Nat.add_le_add_left (Nat.mul_le_mul_right c.leakRate hShorter) c.capacity

end LeakyBucket
