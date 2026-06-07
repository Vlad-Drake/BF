export function Indicator({ isActive }: { isActive: boolean }) {
    return (
        <div className={
            "rounded-full w-5 h-5 border border-gray-200" + (isActive ? " bg-green-500" : " bg-gray-500")
        }>

        </div>
    );
}