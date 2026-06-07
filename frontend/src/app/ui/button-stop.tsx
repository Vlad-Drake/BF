export function ButtonStop({ onClick }: { onClick: () => void }) {
    return (
        <button
            onClick={onClick}
            className="border-2 rounded-lg border-red-500 px-4 cursor-pointer font-medium hover:text-white hover:bg-red-500"
        >
            Stop
        </button>
    );
}