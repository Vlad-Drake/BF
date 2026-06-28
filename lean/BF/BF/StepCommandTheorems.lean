import BF.Basic
import BF.LocalTheorems

--inc
theorem step_inc_doesnt_change_other_cells
    (s s' : State) (hstep : step s .inc = .ok s')
    (i : Fin TAPE_SIZE)
    (hi : i ≠ s.ptr) :
    s'.tape.get i = s.tape.get i := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using incCell_doesnt_change_other_cells s i hi

theorem step_inc_preserves_ptr
    (s s' : State) (hstep : step s .inc = .ok s') :
    s'.ptr = s.ptr := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using incCell_preserves_ptr s

theorem step_inc_preserves_output
    (s s' : State) (hstep : step s .inc = .ok s') :
    s'.output = s.output := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using incCell_preserves_output s


--dec
theorem step_dec_doesnt_change_other_cells
    (s s' : State)
    (hstep : step s .dec = .ok s')
    (i : Fin TAPE_SIZE)
    (hi : i ≠ s.ptr) :
    s'.tape.get i = s.tape.get i := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using decCell_doesnt_change_other_cells s i hi

theorem step_dec_preserves_ptr
    (s s' : State)
    (hstep : step s .dec = .ok s') :
    s'.ptr = s.ptr := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using decCell_preserves_ptr s

theorem step_dec_preserves_output
    (s s' : State)
    (hstep : step s .dec = .ok s') :
    s'.output = s.output := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using decCell_preserves_output s


--left
theorem step_left_preserves_tape
    (s s' : State) (hstep : step s .left = .ok s') :
    s'.tape = s.tape := by
    unfold step at hstep
    cases h : moveLeft s with
    | error e =>
        simp [h] at hstep
    | ok s1 =>
        simp [h] at hstep
        subst s'
        have ht := left_preserves_tape s s1 h
        simpa [sequential] using ht

theorem step_left_preserves_output
    (s s' : State) (hstep : step s .left = .ok s') :
    s'.output = s.output := by
    unfold step at hstep
    cases h : moveLeft s with
    | error e =>
        simp [h] at hstep
    | ok s1 =>
        simp [h] at hstep
        subst s'
        have ho := left_preserves_output s s1 h
        simpa [sequential] using ho


--right
theorem step_right_preserves_tape
    (s s' : State)
    (hstep : step s .right = .ok s') :
    s'.tape = s.tape := by

    unfold step at hstep

    cases h : moveRight s with
    | error e =>
        simp [h] at hstep

    | ok s1 =>
        simp [h] at hstep
        subst s'

        have ht := right_preserves_tape s s1 h
        simpa [sequential] using ht

theorem step_right_preserves_output
    (s s' : State) (hstep : step s .right = .ok s') :
    s'.output = s.output := by
    unfold step at hstep
    cases h : moveRight s with
    | error e =>
        simp [h] at hstep
    | ok s1 =>
        simp [h] at hstep
        subst s'

        have ho := right_preserves_output s s1 h
        simpa [sequential] using ho


--output
theorem step_output_preserves_tape
    (s s' : State) (hstep : step s .output = .ok s') :
    s'.tape = s.tape := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using outputCell_preserves_tape s

theorem step_output_preserves_ptr
    (s s' : State) (hstep : step s .output = .ok s') :
    s'.ptr = s.ptr := by
    unfold step at hstep
    simp at hstep
    subst s'
    simpa [sequential] using outputCell_preserves_ptr s


--input
theorem step_input_doesnt_change_other_cells
    (s s' : State) (v : Fin 256) (i : Fin TAPE_SIZE) (hi : i ≠ s.ptr) (hstep : step s (.input v) = .ok s') :
    s'.tape.get i = s.tape.get i := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact inputCell_only_changes_current_cell s v i hi

theorem step_input_preserves_ptr
    (s s' : State) (v : Fin 256) (hstep : step s (.input v) = .ok s') :
    s'.ptr = s.ptr := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact inputCell_preserved_ptr s v

theorem step_input_preserves_output
    (s s' : State) (v : Fin 256) (hstep : step s (.input v) = .ok s') :
    s'.output = s.output := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact inputCell_preserved_output s v

--loop_s
theorem step_loop_s_preserves_output
    (s s' : State) (target : Nat) (hstep : step s (.loop_s target) = .ok s') :
    s'.output = s.output := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact loop_s_preserves_output s target

theorem step_loop_s_preserves_tape
    (s s' : State) (target : Nat) (hstep : step s (.loop_s target) = .ok s') :
    s'.tape = s.tape := by
    unfold step at hstep
    unfold loopS at hstep
    by_cases h : s.tape.get s.ptr = 0
    · simp [h, jump] at hstep
      subst s'
      rfl
    · simp [h, sequential] at hstep
      subst s'
      rfl

theorem step_loop_s_preserves_ptr
    (s s' : State) (target : Nat) (hstep : step s (.loop_s target) = .ok s') :
    s'.ptr = s.ptr := by
    unfold step at hstep
    unfold loopS at hstep
    by_cases h : s.tape.get s.ptr = 0
    · simp [h, jump] at hstep
      subst s'
      rfl
    · simp [h, sequential] at hstep
      subst s'
      rfl

--loop_e
theorem step_loop_e_preserves_output
    (s s' : State) (target : Nat) (hstep : step s (.loop_e target) = .ok s') :
    s'.output = s.output := by
    unfold step at hstep
    simp at hstep
    subst s'
    exact loop_e_preserves_output s target

theorem step_loop_e_preserves_tape
    (s s' : State) (target : Nat) (hstep : step s (.loop_e target) = .ok s') :
    s'.tape = s.tape := by
    unfold step at hstep
    unfold loopE at hstep
    by_cases h : s.tape.get s.ptr != 0
    · simp [h, jump] at hstep
      subst s'
      rfl
    · simp [h, sequential] at hstep
      subst s'
      rfl

theorem step_loop_e_preserves_ptr
    (s s' : State) (target : Nat) (hstep : step s (.loop_e target) = .ok s') :
    s'.ptr = s.ptr := by
    unfold step at hstep
    unfold loopE at hstep
    by_cases h : s.tape.get s.ptr != 0
    · simp [h, jump] at hstep
      subst s'
      rfl
    · simp [h, sequential] at hstep
      subst s'
      rfl

--pc
theorem step_inc_pc
    (s s' : State) (hstep : step s .inc = .ok s') : s'.pc = s.pc + 1 := by
    unfold step at hstep
    simp at hstep
    subst s'
    rfl

theorem step_dec_pc
    (s s' : State) (hstep : step s .dec = .ok s') :
    s'.pc = s.pc + 1 := by
    unfold step at hstep
    simp at hstep
    subst s'
    rfl

theorem step_output_pc
    (s s' : State) (hstep : step s .output = .ok s') :
    s'.pc = s.pc + 1 := by
    unfold step at hstep
    simp at hstep
    subst s'
    rfl

theorem step_input_pc
    (s s' : State) (v : Fin 256) (hstep : step s (.input v) = .ok s') :
    s'.pc = s.pc + 1 := by
    unfold step at hstep
    simp at hstep
    subst s'
    rfl

theorem step_left_pc
    (s s' : State) (hstep : step s .left = .ok s') :
    s'.pc = s.pc + 1 := by
    unfold step at hstep
    cases h : moveLeft s with
    | error e =>
        simp [h] at hstep
    | ok s1 =>
        simp [h] at hstep
        subst s'
        have hp := left_preserves_pc s s1 h
        simp [sequential, hp]

theorem step_right_pc
    (s s' : State) (hstep : step s .right = .ok s') :
    s'.pc = s.pc + 1 := by
    unfold step at hstep
    cases h : moveRight s with
    | error e =>
        simp [h] at hstep
    | ok s1 =>
        simp [h] at hstep
        subst s'
        have hp := right_preserves_pc s s1 h
        simp [sequential, hp]
