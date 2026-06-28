import BF.Basic
import BF.LocalTheorems
import BF.StepCommandTheorems

--For each command the result is unique
theorem step_deterministic (h1 : step s c = r1) (h2 : step s c = r2) : r1 = r2 := by
    rw [h1] at h2
    exact h2

--Exhaustiveness of step, for each command there is a result
theorem except_complete (x : Except ε α) :
    (∃ a, x = .ok a) ∨ (∃ e, x = .error e) := by
    cases x with
    | ok a =>
        left
        exact ⟨a, rfl⟩
    | error e =>
        right
        exact ⟨e, rfl⟩

--The result of step is always either success or failure.
theorem step_result_is_complete :
    (∃ s', step s c = .ok s') ∨
    (∃ e, step s c = .error e) := by
    exact except_complete (step s c)

--Errors only occur with the left and right commands under certain conditions
theorem step_error_iff (s : State) (c : Command) (e : Errors) :
    step s c = .error e ↔
    (
        (c = .left ∧ s.ptr = 0 ∧ e = Errors.pointer_moveLeft_out_of_bounds) ∨
        (c = .right ∧ s.ptr.val + 1 ≥ TAPE_SIZE ∧ e = Errors.pointer_moveRight_out_of_bounds)
    ) := by
    cases c <;>
    simp [step, moveLeft, moveLeftPtr, moveRight, moveRightPtr, eq_comm]

    case left =>
        by_cases h : s.ptr.val > 0
        · -- ok case
            have hptr : s.ptr ≠ 0 := by
                intro hzero
                have : s.ptr.val = 0 := by
                    simp [hzero]
                omega
            simp [h, hptr]

        · -- error case
            have hptr : s.ptr = 0 := by
                apply Fin.ext
                have hval : s.ptr.val = 0 := by
                    omega
                exact hval
            simp [hptr]

    case right =>
        by_cases h : s.ptr.val + 1 < TAPE_SIZE
        · -- ok case
            simp [h]
            omega
        · -- error case
            have hbound : s.ptr.val + 1 ≥ TAPE_SIZE := by
                omega
            simp [h, hbound]

--In other cases it's always ok
theorem step_ok_iff
    (s : State) (c : Command) :
    (∃ s', step s c = .ok s') ↔
    (
        (c ≠ .left ∨ s.ptr ≠ 0) ∧
        (c ≠ .right ∨ s.ptr.val + 1 < TAPE_SIZE)
    ) := by
    cases c

    case inc =>
        simp [step]

    case dec =>
        simp [step]

    case left =>
        unfold step
        unfold moveLeft
        unfold moveLeftPtr
        by_cases h : s.ptr.val > 0
        · -- ok case
            have hptr : s.ptr ≠ 0 := by
                intro hz
                have hzval : s.ptr.val = 0 := by
                    simp [hz]
                omega
            simp [h, hptr]
        · -- error case
            have hptr : s.ptr = 0 := by
                apply Fin.ext
                exact Nat.eq_zero_of_not_pos h
            simp [hptr]

    case right =>
        unfold step
        unfold moveRight
        unfold moveRightPtr
        by_cases h : s.ptr.val + 1 < TAPE_SIZE
        · -- ok case
            simp [h]
        · -- error case
            have hbound : s.ptr.val + 1 ≥ TAPE_SIZE := by
                omega
            simp [h]

    case output =>
        simp [step]

    case input value =>
        simp [step]

    case loop_s target =>
        simp [step, loopS]

    case loop_e target =>
        simp [step, loopE]

--tape
theorem step_inc_changes_current_cell
    (s s' : State) (hstep : step s .inc = .ok s') :
    s'.tape.get s.ptr = readCell s + 1 := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact incCell_changes_current_cell s

theorem step_dec_changes_current_cell
    (s s' : State)
    (hstep : step s .dec = .ok s') :
    s'.tape.get s.ptr = readCell s - 1 := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact decCell_decrements s

theorem step_input_writes_input
    (s s' : State) (v : Fin 256) (hstep : step s (.input v) = .ok s') :
    s'.tape.get s.ptr = v := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact inputCell_writes_input s v

theorem step_non_current_cells_preserved
    (hstep : step s c = .ok s') (i : Fin TAPE_SIZE) (hi : i ≠ s.ptr) (hmod : c = .inc ∨ c = .dec ∨ (∃ v, c = .input v)) :
    s'.tape.get i = s.tape.get i := by
    rcases hmod with hinc | hrest
    · -- inc
      subst c
      exact step_inc_doesnt_change_other_cells s s' hstep i hi
    · rcases hrest with hdec | hinput
      · -- dec
        subst c
        exact step_dec_doesnt_change_other_cells s s' hstep i hi
      · -- input
        rcases hinput with ⟨v, hv⟩
        subst c
        exact step_input_doesnt_change_other_cells s s' v i hi hstep

theorem step_preserves_tape
    (hstep : step s c = .ok s') (hcmd : c ≠ .inc) (hcmd2 : c ≠ .dec) (hcmd3 : ¬ ∃ v, c = .input v) :
    s'.tape = s.tape := by
    cases c with
    | inc =>
        contradiction

    | dec =>
        contradiction

    | left =>
        exact step_left_preserves_tape s s' hstep

    | right =>
        exact step_right_preserves_tape s s' hstep

    | output =>
        exact step_output_preserves_tape s s' hstep

    | input v =>
        exfalso
        apply hcmd3
        exact ⟨v, rfl⟩

    | loop_s target =>
        exact step_loop_s_preserves_tape s s' target hstep

    | loop_e target =>
        exact step_loop_e_preserves_tape s s' target hstep

--ptr
theorem step_left_change_ptr
    (s s' : State) (hstep : step s .left = .ok s') :
    s'.ptr.val = s.ptr.val - 1 := by
    unfold step at hstep
    cases h : moveLeft s with
    | error e =>
        simp [h] at hstep
    | ok s1 =>
        simp [h] at hstep
        subst s'
        have hp := left_change_ptr s s1 h
        simpa [sequential] using hp

theorem step_right_change_ptr
    (s s' : State)
    (hstep : step s .right = .ok s') :
    s'.ptr.val = s.ptr.val + 1 := by
    unfold step at hstep
    cases h : moveRight s with
    | error e =>
        simp [h] at hstep
    | ok s1 =>
        simp [h] at hstep
        subst s'

        have hp := right_change_ptr s s1 h
        simpa [sequential] using hp

theorem step_preserves_ptr
    (hstep : step s c = .ok s') (hcmd : c ≠ .left) (hcmd2 : c ≠ .right) :
    s'.ptr = s.ptr := by
    cases c with
    | inc =>
        exact step_inc_preserves_ptr s s' hstep

    | dec =>
        exact step_dec_preserves_ptr s s' hstep

    | left =>
        contradiction

    | right =>
        contradiction

    | output =>
        exact step_output_preserves_ptr s s' hstep

    | input v =>
        exact step_input_preserves_ptr s s' v hstep

    | loop_s target =>
        exact step_loop_s_preserves_ptr s s' target hstep

    | loop_e target =>
        exact step_loop_e_preserves_ptr s s' target hstep


--output
theorem step_output_appends_output
    (s s' : State) (hstep : step s .output = .ok s') :
    s'.output = readCell s :: s.output := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using outputCell_appends_output s

theorem step_preserves_output_except_output
    (hstep : step s c = .ok s') (hcmd : c ≠ .output) :
    s'.output = s.output := by
    cases c with
    | inc =>
        simpa using step_inc_preserves_output s s' hstep

    | dec =>
        simpa using step_dec_preserves_output s s' hstep

    | left =>
        simpa using step_left_preserves_output s s' hstep

    | right =>
        simpa using step_right_preserves_output s s' hstep

    | input v =>
        simpa using step_input_preserves_output s s' v hstep

    | output =>
        contradiction

    | loop_s target =>
        simpa using step_loop_s_preserves_output s s' target hstep

    | loop_e target =>
        simpa using step_loop_e_preserves_output s s' target hstep

theorem step_output_is_append_only (hstep : step s c = .ok s') :
    s'.output = s.output ∨ ∃ v, s'.output = v :: s.output := by
    by_cases hc : c = .output
    · subst hc
      exact Or.inr ⟨readCell s, step_output_appends_output s s' hstep⟩
    · exact Or.inl (step_preserves_output_except_output hstep hc)

--pc
--All commands except loop_s and loop_e always increment the program counter.
theorem step_pc_sequential
    (h : step s c = .ok s') (h1 : ∀ t, c ≠ .loop_s t) (h2 : ∀ t, c ≠ .loop_e t) :
    s'.pc = s.pc + 1 := by
    cases c with
    | inc => exact step_inc_pc s s' h
    | dec => exact step_dec_pc s s' h
    | left => exact step_left_pc s s' h
    | right => exact step_right_pc s s' h
    | output => exact step_output_pc s s' h
    | input v => exact step_input_pc s s' v h
    | loop_s target => exact absurd rfl (h1 target)
    | loop_e target => exact absurd rfl (h2 target)

--Skipping the loop: If the cell value is 0, loop_s jumps to target
theorem step_loop_s_jump_when_zero (s : State) (target : Nat) (h_zero : readCell s = 0) :
    step s (.loop_s target) = .ok (jump s target) := by
    unfold step loopS
    rw [show s.tape.get s.ptr = 0 by simpa [readCell] using h_zero]
    rfl

--Entering the loop: if the cell value is != 0, loop_s goes further
theorem step_loop_s_enter_when_nonzero (s : State) (target : Nat) (h_nonzero : readCell s ≠ 0) :
    step s (.loop_s target) = .ok (sequential s) := by
    unfold step loopS
    have h : s.tape.get s.ptr ≠ 0 := by
        simpa [readCell] using h_nonzero
    simp [h]

--Return to the loop: loop_e returns to target if the cell value is non-zero
theorem step_loop_e_jump_when_nonzero (s : State) (target : Nat) (h_nonzero : readCell s ≠ 0) :
    step s (.loop_e target) = .ok (jump s target) := by
    unfold step loopE
    have h : s.tape.get s.ptr ≠ 0 := by
        simpa [readCell] using h_nonzero
    simp [h]

--Exiting the loop: loop_e continues when the cell value is zero
theorem step_loop_e_exit_when_zero (s : State) (target : Nat) (h_zero : readCell s = 0) :
    step s (.loop_e target) = .ok (sequential s) := by
    unfold step loopE
    have h : s.tape.get s.ptr = 0 := by
        simpa [readCell] using h_zero
    simp [h]

theorem step_pc_next_or_jump
    (s s' : State) (c : Command) (hstep : step s c = .ok s') :
    s'.pc = s.pc + 1 ∨ ∃ t, (c = .loop_s t ∨ c = .loop_e t) ∧ s'.pc = t := by
    cases c with
    | inc => exact Or.inl (step_inc_pc s s' hstep)
    | dec => exact Or.inl (step_dec_pc s s' hstep)
    | left => exact Or.inl (step_left_pc s s' hstep)
    | right => exact Or.inl (step_right_pc s s' hstep)
    | output => exact Or.inl (step_output_pc s s' hstep)
    | input v => exact Or.inl (step_input_pc s s' v hstep)
    | loop_s target =>
        by_cases h : readCell s = 0
        ·   have he := step_loop_s_jump_when_zero s target h
            have hcomb := hstep.symm.trans he
            injection hcomb with heq
            exact Or.inr ⟨target, Or.inl rfl, by rw [heq]; exact jump_pc s target⟩
        ·   have he := step_loop_s_enter_when_nonzero s target h
            have hcomb := hstep.symm.trans he
            injection hcomb with heq
            exact Or.inl (by rw [heq]; exact sequential_pc s)
    | loop_e target =>
        by_cases h : readCell s = 0
        ·   have he := step_loop_e_exit_when_zero s target h
            have hcomb := hstep.symm.trans he
            injection hcomb with heq
            exact Or.inl (by rw [heq]; exact sequential_pc s)
        ·   have he := step_loop_e_jump_when_nonzero s target h
            have hcomb := hstep.symm.trans he
            injection hcomb with heq
            exact Or.inr ⟨target, Or.inr rfl, by rw [heq]; exact jump_pc s target⟩
