--========================
--Commands
inductive Command
    | inc
    | dec
    | left
    | right
    | output
    | input (value : (Fin 256))
    | loop_s (target : Nat)
    | loop_e (target : Nat)

--========================
--Memory register
abbrev TAPE_SIZE : Nat := 30000

abbrev Tape := Vector (Fin 256) TAPE_SIZE

def initTape : Tape := Vector.replicate TAPE_SIZE (0 : (Fin 256))

--========================
--Memory register pointer
abbrev Ptr := Fin TAPE_SIZE

--========================
--State
structure State where
    tape : Tape
    ptr : Ptr
    pc : Nat
    output : List (Fin 256)

def initState : State :=
{
    tape := initTape,
    ptr := 0,
    pc := 0,
    output := [],
}

--========================
--Errors
inductive Errors
    | pointer_moveLeft_out_of_bounds
    | pointer_moveRight_out_of_bounds

--========================
--The result of transition to a new state
inductive Result
    | ok (s : State)
    | error (e : Errors)

--========================
--Helpers
def writeCell (s : State) (v : Fin 256) : State :=
{
    s with
    tape := s.tape.set s.ptr v
}

def readCell (s : State) : Fin 256 :=
    s.tape.get s.ptr

def incCell (s : State) : State :=
    writeCell s (readCell s + 1)

def decCell (s : State) : State :=
    writeCell s (readCell s - 1)

def moveLeftPtr (p : Fin TAPE_SIZE) : Except Errors (Fin TAPE_SIZE) :=
    if h : p.val > 0 then
        .ok ⟨p.val - 1, by omega⟩
    else
        .error Errors.pointer_moveLeft_out_of_bounds

def moveRightPtr (p : Fin TAPE_SIZE) : Except Errors (Fin TAPE_SIZE) :=
    if h : p.val + 1 < TAPE_SIZE then
        .ok ⟨p.val + 1, h⟩
    else
        .error Errors.pointer_moveRight_out_of_bounds

def moveLeft (s : State) : Except Errors State :=
    match moveLeftPtr s.ptr with
        | .ok ptr =>
            .ok { s with ptr := ptr}
        | .error e =>
            .error e

def moveRight (s : State) : Except Errors State :=
    match moveRightPtr s.ptr with
        | .ok prt =>
            .ok { s with ptr := prt}
        | .error e =>
            .error e

def outputCell (s : State) : State :=
    let val := s.tape.get s.ptr
    { s with output := val :: s.output }

def inputCell (s : State) (v : Fin 256) : State := writeCell s v

def sequential (s : State) : State :=
    { s with pc := s.pc + 1 }

def jump (s : State) (target : Nat) : State :=
    {s with pc := target}

def loopS (s : State) (target : Nat) : State :=
    if s.tape.get s.ptr = 0 then
        jump s target
    else
        sequential s

def loopE (s : State) (target : Nat) : State :=
    if s.tape.get s.ptr != 0 then
        jump s target
    else
        sequential s

--========================
--Executing instructions
def step (s : State) (c : Command) : Except Errors State :=
    match c with
        | .inc => .ok (sequential (incCell s))

        | .dec => .ok (sequential (decCell s))

        | .left =>
            match moveLeft s with
            | .ok s' => .ok (sequential s')
            | .error e => .error e

        | .right =>
            match moveRight s with
            | .ok s' => .ok (sequential s')
            | .error e => .error e

        | .output => .ok (sequential (outputCell s))

        | .input value => .ok (sequential (inputCell s value))

        | .loop_s target => .ok (loopS s target)

        | .loop_e target => .ok (loopE s target)
