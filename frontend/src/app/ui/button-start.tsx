export function ButtonStart({ onClick }: { onClick: () => void }) {
    return (
        <button
            onClick={() => onClick()}
            className="border-2 rounded-lg border-green-500 px-4 cursor-pointer font-medium hover:text-white hover:bg-green-500"
        >
            Start
        </button>
    );
}