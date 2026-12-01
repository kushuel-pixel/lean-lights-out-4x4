"use strict";
// 0..15 in row-major order; -1 means there is no hole.
const boards = [[-1, 7], [0, 8], [1, 7], [5, 8]];
const count = x => { let n = 0; for (; x; x &= x - 1) n++; return n; };
for (const [hole, worst] of boards) {
  const cells = Array.from({length: 16}, (_, i) => i).filter(i => i !== hole);
  const columns = cells.map(i => cells.reduce((mask, j) =>
    Math.abs((i >> 2) - (j >> 2)) + Math.abs((i % 4) - (j % 4)) <= 1
      ? mask | (1 << j) : mask, 0));
  const minimum = new Map();
  const quiet = [];
  for (let m = 0; m < 2 ** cells.length; m++) {
    let lamps = 0, presses = 0;
    for (let i = 0; i < cells.length; i++) if ((m >> i) & 1) {
      lamps ^= columns[i]; presses |= 1 << cells[i];
    }
    if (lamps === 0) quiet.push(presses);
    const n = count(presses);
    minimum.set(lamps, Math.min(n, minimum.get(lamps) ?? Infinity));
  }
  const bfs = new Map([[0, 0]]), queue = [0];
  for (let i = 0; i < queue.length; i++) for (const toggle of columns) {
    const next = queue[i] ^ toggle;
    if (!bfs.has(next)) { bfs.set(next, bfs.get(queue[i]) + 1); queue.push(next); }
  }
  if (minimum.size !== bfs.size || [...minimum].some(([s,n]) => bfs.get(s) !== n)) {
    throw Error("Enumeration and BFS differ");
  }
  if (Math.max(...minimum.values()) !== worst) throw Error("Unexpected maximum");
  // Classify each switch by whether each quiet mask toggles its use.
  const groups = new Map();
  for (const cell of cells) {
    const signature = quiet.map(x => (x >> cell) & 1).join("");
    if (!groups.has(signature)) groups.set(signature, []);
    groups.get(signature).push(cell);
  }
  const invariant = [...groups].find(([key]) => !key.includes("1"))?.[1] ?? [];
  const hard = [...minimum].filter(([,n]) => n === worst);
  console.log(JSON.stringify({hole,worst,reachable: minimum.size,hard: hard.length,
    example: hard[0][0],quiet,invariant,groups: [...groups.values()]}));
}
