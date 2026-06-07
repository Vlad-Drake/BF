import { useLayoutEffect, useRef } from "react";

export function Textarea({
    value,
    onChange,
}: {
    value: string,
    onChange: (value: string) => void,
}) {
    const ref = useRef<HTMLTextAreaElement>(null);

    useLayoutEffect(() => {
        const el = ref.current;
        if (!el) return;

        el.style.height = "auto";

        el.style.height = el.scrollHeight + "px";
    }, [value]);

    return (
        <textarea
            ref={ref}
            value={value}
            onChange={e => onChange(e.target.value)}
            className="
                        w-140
                        p-2
                        border-2
                        border-gray-500
                        rounded-lg
                        resize-none
                        overflow-hidden
                        outline-none
                        focus:border-blue-500
                        transition-all
                    "
            placeholder="Code..."
            style={{
                minHeight: "24px",
            }}
        />
    );
}