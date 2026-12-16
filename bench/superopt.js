// superopt.js - SUPEROPT on examples/sums.pl: Prolog (the reference engine), plain Detlog (JIT), MNN Detlog
// (JIT, with SUPEROPT) and MNN Detlog's C export.  Microseconds per run, as in compare.js.
//   node bench/superopt.js
'use strict';
const fs = require('fs'), cp = require('child_process'), path = require('path'), os = require('os');
const root = path.resolve(__dirname, '..');
for (const f of ['core', 'engine', 'builtins', 'convert', 'detlog_engine', 'detlog_fast', 'detlog_interp', 'backconv', 'algebra', 'rewrite', 'cgen', 'proof', 'stats', 'examples']) require(path.join(root, 'src', f + '.js'));
const P = globalThis.PL2D;
P.C_RUNTIME = fs.readFileSync(path.join(root, 'src', 'runtime.c'), 'utf8');
const QS = ['sumto(10000, S)', 'sumsq(10000, S)', 'range_sum(1, 100000, S)', 'range_sq(1, 100000, S)'];
const time = fn => { let n = 0; const w = performance.now(); while (performance.now() - w < 100) { fn(); n++; } const ts = []; for (let b = 0; b < 3; b++) { const t = performance.now(); for (let i = 0; i < n; i++) fn(); ts.push((performance.now() - t) / n * 1000); } ts.sort((a, b) => a - b); return ts[1]; };
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'pl2d-so-'));
const ex = P.EXAMPLES.find(e => e.id === 'sums');
console.log('| query | Prolog µs | plain Detlog (JIT) µs | MNN Detlog (JIT) µs | MNN Detlog, C export µs | same answers |');
console.log('| --- | ---: | ---: | ---: | ---: | --- |');
for (const q of QS) {
  const plain = P.convert(ex.src, { mnn: false, queries: [q] }), mnn = P.convert(ex.src, { mnn: true, queries: [q] });
  const pp = P.loadProgram(plain.text), pm = P.loadProgram(mnn.text), sp = P.loadProgram(ex.src), pq = P.readTerm(q);
  const a = plain.queries[0], b = mnn.queries[0];
  const ref = P.runQuery(sp, pq, { stepLimit: 1e9 }).answers.map(x => x.text);
  const got = P.runDetlogFast(pm, b.pred, b.vars, { stepLimit: 1e10 }).answers.map(x => x.text);
  const { code } = P.toC(mnn.text, { queries: mnn.queries, source: mnn.source });
  fs.writeFileSync(tmp + '/p.c', code); cp.execSync('cc -O2 -w -o ' + tmp + '/p ' + tmp + '/p.c -lm');
  const per = reps => { const out = cp.execFileSync(tmp + '/p', ['-r', String(reps)]).toString(); const m = out.match(/([0-9.]+) ms per run/); return m ? +m[1] * 1000 : NaN; };
  const c = [per(200000), per(200000), per(200000)].sort((x, y) => x - y)[1];
  const f = x => x < 10 ? x.toFixed(3) : x.toFixed(1);
  console.log('| `' + q + '` | ' + [time(() => P.runQuery(sp, pq, { stepLimit: 1e9 })), time(() => P.runDetlogFast(pp, a.pred, a.vars, { stepLimit: 1e10 })), time(() => P.runDetlogFast(pm, b.pred, b.vars, { stepLimit: 1e10 })), c].map(f).join(' | ') + ' | ' + (JSON.stringify(ref) === JSON.stringify(got) ? 'yes' : 'NO') + ' |');
}
