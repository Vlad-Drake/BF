import { useEffect, useRef, useState } from 'react'
import type { WorkerInput, WorkerOutput } from '../worker/messages';
import { parseProgram } from '../domain/parser';
import type { Fin256 } from '../domain/types';
import WorkerUrl from "../worker/worker?worker";
import { ModalWindowInput } from './ui/modal-window-input';
import { ButtonStart } from './ui/button-start';
import { ButtonStop } from './ui/button-stop';
import { Indicator } from './ui/indicator';
import { Textarea } from './ui/textarea';
import { Output } from './ui/output';
import { Root } from './ui/root';

export function App() {
    const workerRef = useRef<Worker | null>(null);

    const [code, setCode] = useState('');
    const [output, setOutput] = useState<string>('');
    const [isOpen, setIsOpen] = useState<boolean>(false);
    const [isActive, setIsActive] = useState(false);

    const send = (msg: WorkerInput) =>
        workerRef.current?.postMessage(msg);

    useEffect(() => {
        const worker = new WorkerUrl();

        worker.onmessage = (e: MessageEvent<WorkerOutput>) => {
            const msg = e.data;

            switch (msg.type) {
                case "request-input": {
                    setIsOpen(true);
                    break;
                }
                case "halted": {
                    const output = msg.state.output.toReversed();
                    setOutput(output.map(cell => cell.value + '').join(' '));

                    setIsActive(false);
                    break;
                }
                case "error": {
                    setIsActive(false);
                    setOutput(msg.error);
                    break;
                }
            }
        };

        workerRef.current = worker;

        return () => {
            worker.terminate()
            workerRef.current = null;
        };

    }, []);

    const handleStart = () => {
        try {
            const program = parseProgram(code);

            if (program.type === 'ok') {
                send({
                    type: "execute",
                    program: program.value
                });
                setIsActive(true);
            }
            if (program.type === 'error') {
                setOutput(program.error);
                setIsActive(false);
            }

        } catch (e) {
            setOutput((e as Error).message);
            setIsActive(false);
        }
    }
    const handleStop = () => {
        send({
            type: "stop"
        });
        setIsActive(false);
    };
    const handleInputSend = (value: Fin256) => {
        send({
            type: "input",
            value
        });
        setIsOpen(false);
    }

    return (
        <Root
            input={<>
                <Textarea value={code} onChange={setCode} />
                <ModalWindowInput isOpen={isOpen} handleClose={handleInputSend} />
            </>}
            actions={<>
                <ButtonStart onClick={handleStart} />
                <ButtonStop onClick={handleStop} />
            </>}
            output={<Output output={output} />}
            indicator={<Indicator isActive={isActive} />}
        />
    );
}
