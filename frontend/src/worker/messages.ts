import type { ExecutableInstruction } from "../domain/parser";
import type { Fin256 } from "../domain/types";
import type { State } from "../domain/domain";

export type WorkerInput =
    | { type: 'execute', program: ReadonlyArray<ExecutableInstruction> }
    | { type: 'stop' }
    | { type: 'input', value: Fin256 }

export type WorkerOutput =
    | { type: "request-input" }
    | { type: "halted", state: State }
    | { type: "error", error: string };