import BF.Basic

--========================
--Auxiliary theorems
theorem vector_get_set_ne
    (xs : Vector α n) (i j : Fin n) (x : α)
    (h : i ≠ j) :
    (xs.set j x)[i.val] = xs[i.val] := by
    classical
    have hne : j.val ≠ i.val := by
        intro hEq
        exact h (Fin.ext hEq.symm)
    have hset :=
        Vector.getElem_set
        (xs := xs)
        (i := j.val)
        (j := i.val)
        (x := x)
        (hi := j.isLt)
        (hj := i.isLt)
    exact hset ▸ (by
        simp [hne])

--========================
--Some invariants

--Pointer out of bounds causes an error
theorem moveLeft_at_zero : moveLeftPtr (0 : Fin TAPE_SIZE) = Except.error Errors.pointer_moveLeft_out_of_bounds := by
    simp [moveLeftPtr]

theorem moveRight_at_zero : moveRightPtr (29999 : Fin TAPE_SIZE) = Except.error Errors.pointer_moveRight_out_of_bounds := by
    simp [moveRightPtr]
    decide

--========================
--Local theorems

--Incrementing a cell increases its value by 1
theorem incCell_changes_current_cell (s : State) :
    (incCell s).tape.get s.ptr = readCell s + 1 := by
    simp [incCell, readCell, writeCell]
    unfold Vector.get
    simp

theorem incCell_doesnt_change_other_cells (s : State) (i : Fin TAPE_SIZE) (h : i ≠ s.ptr) :
    (incCell s).tape.get i = s.tape.get i := by
    unfold incCell writeCell
    have h := vector_get_set_ne s.tape i s.ptr (s.tape.get s.ptr + 1) h
    simpa [Vector.get] using h

--Incrementing a cell does not change the memory register pointer.
theorem incCell_preserves_ptr (s : State) : (incCell s).ptr = s.ptr := by
    simp [incCell, readCell, writeCell]

--Incrementing a cell does not change the output.
theorem incCell_preserves_output (s : State) : (incCell s).output = s.output := by
    simp [incCell, readCell, writeCell]


--Decrementing a cell decreases its value by 1.
theorem decCell_decrements (s : State) : (decCell s).tape.get s.ptr = readCell s - 1 := by
    simp [decCell, readCell, writeCell]
    unfold Vector.get
    simp

theorem decCell_doesnt_change_other_cells (s : State) (i : Fin TAPE_SIZE) (h : i ≠ s.ptr) :
    (decCell s).tape.get i = s.tape.get i := by
    unfold decCell writeCell
    have h := vector_get_set_ne s.tape i s.ptr (s.tape.get s.ptr - 1) h
    simpa [Vector.get] using h

--Decrementing a cell does not change the memory register pointer.
theorem decCell_preserves_ptr (s : State) : (decCell s).ptr = s.ptr := by
    simp [decCell, readCell, writeCell]

--Decrementing a cell does not change the output.
theorem decCell_preserves_output (s : State) : (decCell s).output = s.output := by
    simp [decCell, readCell, writeCell]


--left decrements the memory register pointer by 1
theorem left_change_ptr (s s' : State) (h : moveLeft s = .ok s') :
    s'.ptr.val = s.ptr.val - 1 := by
    unfold moveLeft moveLeftPtr at h
    by_cases hpos : 0 < (s.ptr : Nat)
    · -- ok case
        simp [hpos] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp [hpos] at h

--left does not change tape
theorem left_preserves_tape (s s' : State) (h : moveLeft s = .ok s') : s'.tape = s.tape := by
    unfold moveLeft at h
    by_cases hpos : 0 < (s.ptr : Nat)
    · -- ok case
        simp [moveLeftPtr, hpos] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp [moveLeftPtr, hpos] at h

--left does not change output
theorem left_preserves_output (s s' : State) (h : moveLeft s = .ok s') : s'.output = s.output := by
    unfold moveLeft at h
    by_cases hpos : 0 < (s.ptr : Nat)
    · -- ok case
        simp [moveLeftPtr, hpos] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp [moveLeftPtr, hpos] at h


--right increments the memory register pointer by 1
theorem right_change_ptr (s s' : State) (h : moveRight s = .ok s') : s'.ptr.val = s.ptr.val + 1 := by
    unfold moveRight moveRightPtr at h
    by_cases hbound : (s.ptr : Nat) + 1 < TAPE_SIZE
    · -- ok case
        simp only [hbound] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp only [hbound] at h
        contradiction

--right does not change tape
theorem right_preserves_tape (s s' : State) (h : moveRight s = .ok s') : s'.tape = s.tape := by
    unfold moveRight moveRightPtr at h
    by_cases hbound : (s.ptr : Nat) + 1 < TAPE_SIZE
    · -- ok case
        simp only [hbound] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp only [hbound] at h
        contradiction

--right does not change output
theorem right_preserves_output (s s' : State) (h : moveRight s = .ok s') : s'.output = s.output := by
    unfold moveRight moveRightPtr at h
    by_cases hbound : (s.ptr : Nat) + 1 < TAPE_SIZE
    · -- ok case
        simp only [hbound] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp only [hbound] at h
        contradiction


--output appends the cell value to the beginning of the output
theorem outputCell_appends_output (s : State) : (outputCell s).output = readCell s :: s.output := by
    simp [outputCell, readCell]

--output does not change tape
theorem outputCell_preserves_tape (s : State) : (outputCell s).tape = s.tape := by
    rfl

--output does not change ptr
theorem outputCell_preserves_ptr (s : State) : (outputCell s).ptr = s.ptr := by
    rfl


--input writes a value to the cell pointed to by the pointer
theorem inputCell_writes_input (s : State) (v : Fin 256) : (inputCell s v).tape.get s.ptr = v := by
    unfold inputCell writeCell
    change (s.tape.set s.ptr v).get s.ptr = v
    unfold Vector.get
    simp

theorem inputCell_only_changes_current_cell (s : State) (v : Fin 256) (i : Fin TAPE_SIZE) (h : i ≠ s.ptr) :
    (inputCell s v).tape.get i = s.tape.get i := by
    unfold inputCell writeCell
    have h := vector_get_set_ne s.tape i s.ptr v h
    simpa [Vector.get] using h

--input does not change output
theorem inputCell_preserved_output (s : State) (v : Fin 256) : (inputCell s v).output = s.output := by
    rfl

--input does not change ptr
theorem inputCell_preserved_ptr (s : State) (v : Fin 256) : (inputCell s v).ptr = s.ptr := by
    rfl


theorem loop_s_preserves_output
    (s : State) (target : Nat) :
    (loopS s target).output = s.output := by
    unfold loopS
    by_cases h : s.tape.get s.ptr = 0
    · simp [h, jump]
    · simp [h, sequential]

theorem loop_s_preserves_tape
    (s : State) (target : Nat) :
    (loopS s target).tape = s.tape := by
    unfold loopS
    by_cases h : s.tape.get s.ptr = 0
    · simp [h, jump]
    · simp [h, sequential]

theorem loop_s_preserves_ptr
    (s : State) (target : Nat) :
    (loopS s target).ptr = s.ptr := by
    unfold loopS
    by_cases h : s.tape.get s.ptr = 0
    · simp [h, jump]
    · simp [h, sequential]

theorem loop_e_preserves_output
    (s : State) (target : Nat) :
    (loopE s target).output = s.output := by
    unfold loopE
    by_cases h : s.tape.get s.ptr != 0
    · simp [h, jump]
    · simp [h, sequential]

theorem loop_e_preserves_tape
    (s : State) (target : Nat) :
    (loopE s target).tape = s.tape := by
    unfold loopE
    by_cases h : s.tape.get s.ptr != 0
    · simp [h, jump]
    · simp [h, sequential]

theorem loop_e_preserves_ptr
    (s : State) (target : Nat) :
    (loopE s target).ptr = s.ptr := by
    unfold loopE
    by_cases h : s.tape.get s.ptr != 0
    · simp [h, jump]
    · simp [h, sequential]


--sequential increments the program counter by 1
theorem sequential_pc (s : State) : (sequential s).pc = s.pc + 1 := by
    rfl

--jump sets the program counter to target
theorem jump_pc (s : State) (target : Nat) : (jump s target).pc = target := by
    rfl

theorem left_preserves_pc (s s' : State) (h : moveLeft s = .ok s') : s'.pc = s.pc := by
    unfold moveLeft at h
    by_cases hpos : 0 < (s.ptr : Nat)
    · -- ok case
        simp [moveLeftPtr, hpos] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp [moveLeftPtr, hpos] at h

theorem right_preserves_pc (s s' : State) (h : moveRight s = .ok s') : s'.pc = s.pc := by
    unfold moveRight moveRightPtr at h
    by_cases hbound : (s.ptr : Nat) + 1 < TAPE_SIZE
    · -- ok case
        simp only [hbound] at h
        rcases h with ⟨rfl⟩
        rfl
    · -- error case
        simp only [hbound] at h
        contradiction
