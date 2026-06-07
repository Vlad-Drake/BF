import { INIT_STATE, step, type Errors, type Result, type State } from "../domain/domain";
import type { ExecutableInstruction } from "../domain/parser";
import { fin256, type Fin256 } from "../domain/types";
import type { WorkerInput, WorkerOutput } from "./messages";

let program: ReadonlyArray<ExecutableInstruction> = [];
let state: State | null = null;

let isRunning = false;
let isWaiting = false;
let inputValue: Fin256 | null = null;

function post(msg: WorkerOutput) {
    postMessage(msg);
}

function execStep(): boolean {
    if (!state) return false;

    const command = program?.[state.pc.value];
    let result: Result<State, Errors>;

    if (!command) {
        post({ type: "halted", state });
        isRunning = false;
        return false;
    }

    if (command.tag === "input") {
        if (inputValue === null) {
            post({ type: "request-input" });
            isWaiting = true;
            return false;
        }

        result = step(state, { ...command, value: inputValue });
        inputValue = null;
    } else {
        result = step(state, command);
    }

    if (result.type === "error") {
        post({ type: "error", error: result.error });
        isRunning = false;
        return false;
    }

    state = result.value;

    return true;
}

function execute() {
    const loop = () => {
        if (!isRunning || isWaiting) return;

        for (let i = 0; i < 1000; i++) {
            const ok = execStep();
            if (!ok) return;
        }

        setTimeout(loop, 0);
    };

    loop();
}

self.onmessage = (e: MessageEvent<WorkerInput>) => {
    const msg = e.data;

    switch (msg.type) {
        case "execute": {
            program = msg.program;
            state = INIT_STATE;
            isRunning = true;
            isWaiting = false;
            execute();
            break;
        }
        case "stop": {
            isRunning = false;
            break;
        }
        case "input": {
            inputValue = msg.value;
            if (isWaiting) {
                isWaiting = false;
                execute();
            }
            break;
        }
    }
};
