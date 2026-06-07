import { nat, type Nat } from "./types";

export type ExecutableInstruction =
    | { tag: 'inc' }
    | { tag: 'dec' }
    | { tag: 'left' }
    | { tag: 'right' }
    | { tag: 'output' }
    | { tag: 'input', value: undefined }
    | { tag: 'loop_s', target: Nat }
    | { tag: 'loop_e', target: Nat }

type ParsingCommand =
    | { tag: 'inc' }
    | { tag: 'dec' }
    | { tag: 'left' }
    | { tag: 'right' }
    | { tag: 'output' }
    | { tag: 'input', value: undefined }
    | { tag: 'loop_s', target: undefined | Nat }
    | { tag: 'loop_e', target: undefined | Nat }

function parseCommand(char: string): ParsingCommand | null {
    switch (char) {
        case '+': return { tag: 'inc' };
        case '-': return { tag: 'dec' }
        case '<': return { tag: 'left' };
        case '>': return { tag: 'right' };
        case '.': return { tag: 'output' };
        case ',': return { tag: 'input', value: undefined };
        case '[': return { tag: 'loop_s', target: undefined };
        case ']': return { tag: 'loop_e', target: undefined };
        default:
            return null;
    }
}

type ParseError =
    | 'parse_unexpected_loop_e'
    | 'parse_unclosed_loop_s'
    | 'parse_targets_undefined'

type ParseResult<T, E> =
    | { type: 'ok', value: T }
    | { type: 'error', error: E }

export function parseProgram(source: string): ParseResult<ExecutableInstruction[], ParseError> {
    const commands: ParsingCommand[] = [];

    const stack: number[] = [];

    for (const char of source) {
        const command = parseCommand(char);

        if (command === null)
            continue;

        const currentIndex = commands.length;

        commands.push(command);

        if (command.tag === 'loop_s') {
            stack.push(currentIndex);
        }

        if (command.tag === 'loop_e') {

            const startIndex = stack.pop();

            if (startIndex === undefined) {
                return {
                    type: 'error',
                    error: 'parse_unexpected_loop_e'
                };
            }

            if (commands[startIndex].tag === 'loop_s')
                commands[startIndex] = {
                    tag: commands[startIndex].tag,
                    target: nat.inc(nat.create(currentIndex))
                };

            if (commands[currentIndex].tag === 'loop_e')
                commands[currentIndex] = {
                    tag: commands[currentIndex].tag,
                    target: nat.create(startIndex)
                };
        }
    }

    if (stack.length > 0) {
        return {
            type: 'error',
            error: 'parse_unclosed_loop_s'
        };
    }

    let isAllTargets = true;
    for (const ins of commands) {
        if (ins.tag === 'loop_s' && ins.target === undefined || ins.tag === 'loop_e' && ins.target === undefined)
            isAllTargets = false;

    }

    if (!isAllTargets) {
        return {
            type: 'error',
            error: 'parse_targets_undefined'
        };
    }

    return {
        type: 'ok',
        value: commands as ExecutableInstruction[]
    };
}