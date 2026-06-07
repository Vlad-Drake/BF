import { useState } from "react";
import { createPortal } from "react-dom";
import { fin256, type Fin256 } from "../../domain/types";

export function ModalWindowInput({
    isOpen,
    handleClose,
}: {
    isOpen: boolean,
    handleClose: (v: Fin256) => void,
}) {
    const [inputValue, setInputValue] = useState<string>('');

    if (!isOpen) return null;
    return (
        createPortal(
            <div className='inset-0 bg-[rgba(0,0,0,0.8)] flex fixed py-4 overflow-y-auto items-start min-h-full z-50'>
                <div className='m-auto bg-white rounded-lg min-h-12.5 min-w-12.5 p-4'>
                    <div className='flex flex-col gap-4'>
                        <h1>Введите число</h1>

                        <input
                            type='number'
                            className='
                                p-2
                                border-2
                                border-gray-500
                                rounded-lg
                                outline-none
                                focus:border-blue-500
                            '
                            autoFocus
                            value={inputValue}
                            onChange={e => setInputValue(fin256.create(+e.target.value).value.toString())}
                        />

                        <button
                            className="border-2 rounded-lg border-green-500 px-4 cursor-pointer font-medium hover:text-white hover:bg-green-500"
                            onClick={() => { handleClose(fin256.create(+inputValue)); setInputValue('') }}
                        >
                            Send
                        </button>
                    </div>
                </div>
            </div>
            , document.body
        )
    );
}