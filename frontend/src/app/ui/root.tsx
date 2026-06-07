export function Root({
    input,
    actions,
    output,
    indicator
}: {
    input: React.ReactNode,
    actions: React.ReactNode,
    output: React.ReactNode,
    indicator: React.ReactNode
}) {
    return (
        <div className='container mx-auto p-5'>
            <div className="flex gap-5 my-15">
                <div className='flex flex-col'>
                    {input}
                </div>
                <div className='flex flex-col gap-4 flex-1'>
                    <div className='flex gap-2'>
                        {actions}

                        {indicator}
                    </div>
                    {output}
                </div>
            </div>
        </div>
    );
}