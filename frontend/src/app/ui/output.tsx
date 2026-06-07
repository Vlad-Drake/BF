export function Output({ output }: { output: string }) {
    return (
        <div className='border border-gray-500 min-h-4 p-2 w-full'>
            <p className='text-left'>Output: {output}</p>
        </div>
    );
}