import type {
    Fin256,
    Fin30000,
    Nat
} from "./types";
import {
    fin256,
    fin30000,
    nat,
} from "./types";
//========================
//Commands
export type Command =
    | { tag: 'inc' }
    | { tag: 'dec' }
    | { tag: 'left' }
    | { tag: 'right' }
    | { tag: 'output' }
    | { tag: 'input', value: Fin256 }
    | { tag: 'loop_s', target: Nat }
    | { tag: 'loop_e', target: Nat }

//========================
//Memory register
const TAPE_SIZE = nat.create(30000).value;

export type Tape = ReadonlyArray<Fin256>;

function initTape() {
    return Array.from({ length: TAPE_SIZE }, () => fin256.zero())
}

//========================
//Memory register pointer
type Ptr = Fin30000;

//========================
//State
export type State = {
    tape: Tape,
    ptr: Ptr,
    pc: Nat,
    output: ReadonlyArray<Fin256>,
}
export const INIT_STATE: State = {
    tape: initTape(),
    ptr: fin30000.zero(),
    pc: nat.zero(),
    output: Array(0),
}

//========================
//Errors
export type Errors =
    | 'pointer_moveLeft_out_of_bounds'
    | 'pointer_moveRight_out_of_bounds'

//========================
//The result of transition to a new state
export type Result<T, E> =
    | { type: 'ok', value: T }
    | { type: 'error', error: E }

//========================
//Helpers
function writeCell(s: State, v: Fin256): State {
    const tape = [...s.tape];
    tape[s.ptr.value] = v;
    return {
        ...s,
        tape
    };
}

function readCell(s: State): Fin256 {
    return s.tape[s.ptr.value];
}
function incCell(s: State): State {
    return writeCell(s, (fin256.inc(readCell(s))));
}
function decCell(s: State): State {
    return writeCell(s, (fin256.dec(readCell(s))));
}

function moveLeftPtr(p: Ptr): Result<Ptr, Errors> {
    if (p.value > 0) {
        return {
            type: 'ok',
            value: fin30000.dec(p)
        }
    }
    return {
        type: 'error',
        error: 'pointer_moveLeft_out_of_bounds'
    }
}
function moveRightPtr(p: Ptr): Result<Ptr, Errors> {
    if (p.value + 1 < TAPE_SIZE) {
        return {
            type: 'ok',
            value: fin30000.inc(p)
        }
    }
    return {
        type: 'error',
        error: 'pointer_moveRight_out_of_bounds'
    }
}
function moveLeft(s: State): Result<State, Errors> {
    const newPtrRes = moveLeftPtr(s.ptr);
    if (newPtrRes.type === 'ok') {
        return {
            type: 'ok',
            value: { ...s, ptr: newPtrRes.value },
        }
    }
    return {
        type: 'error',
        error: newPtrRes.error,
    }
}
function moveRight(s: State): Result<State, Errors> {
    const newPtrRes = moveRightPtr(s.ptr);
    if (newPtrRes.type === 'ok') {
        return {
            type: 'ok',
            value: { ...s, ptr: newPtrRes.value },
        }
    }
    return {
        type: 'error',
        error: newPtrRes.error,
    }
}

function outputCell(s: State): State {
    const val = s.tape[s.ptr.value];
    return { ...s, output: [val, ...s.output] };
}
function inputCell(s: State, v: Fin256): State {
    const tape = [...s.tape];
    tape[s.ptr.value] = v;

    return { ...s, tape };
}

function sequential(s: State): State {
    return ({ ...s, pc: nat.inc(s.pc) });
}
function jump(s: State, target: Nat): State {
    return ({ ...s, pc: target });
}

function loopS(s: State, target: Nat): State {
    if (s.tape[s.ptr.value].value === 0) {
        return jump(s, target);
    } else {
        return sequential(s);
    }
}
function loopE(s: State, target: Nat): State {
    if (s.tape[s.ptr.value].value !== 0) {
        return jump(s, target);
    } else {
        return sequential(s);
    }
}

//========================
//Executing instructions
export function step(s: State, c: Command): Result<State, Errors> {
    switch (c.tag) {
        case 'inc':
            return {
                type: 'ok',
                value: sequential(incCell(s))
            }
        case 'dec':
            return {
                type: 'ok',
                value: sequential(decCell(s))
            }
        case 'left': {
            const newStateRes = moveLeft(s);
            if (newStateRes.type === 'ok') {
                return {
                    type: 'ok',
                    value: sequential(newStateRes.value)
                }
            }
            return {
                type: 'error',
                error: newStateRes.error
            }
        }
        case 'right': {
            const newStateRes = moveRight(s);
            if (newStateRes.type === 'ok') {
                return {
                    type: 'ok',
                    value: sequential(newStateRes.value)
                };
            } else {
                return {
                    type: 'error',
                    error: newStateRes.error
                }
            }
        }
        case 'output': {
            return {
                type: 'ok',
                value: sequential(outputCell(s))
            }
        }
        case 'input':
            return {
                type: 'ok',
                value: sequential(inputCell(s, c.value))
            }

        case 'loop_s':
            return {
                type: 'ok',
                value: loopS(s, c.target)
            }

        case 'loop_e':
            return {
                type: 'ok',
                value: loopE(s, c.target)
            }
    }
}
