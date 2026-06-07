# React + TypeScript + Vite

## Running the Project
Run the following commands from the project root directory:

1. Install dependencies
```bash
npm install
```
2. Start the development server
```bash
npm run dev
```

## Choice and rationale for non-blocking execution
Several approaches to non-blocking execution were considered for this task: running on the main thread with computation chunking, using microtasks (Promise, queueMicrotask), macrotasks (setTimeout, setInterval), and Web Workers.

Approaches that execute on the main thread require manual execution time management (chunking) to achieve a balance between interpreter performance and user interface responsiveness. This balance depends on the characteristics of the user's device and may vary across different environments.

A Web Worker provides execution isolation by running the interpreter in a separate event loop. This eliminates the need for manual execution time management and ensures consistent UI responsiveness regardless of device performance. For this reason, a Web Worker was chosen as the primary execution model.

The Web Audio API and requestAnimationFrame were not considered for this task.