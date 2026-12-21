// Summarise an audit: node tools/rpc-audit/report.mjs [AUDIT_DIR]
// p per provider: wrong finalized answers / finalized answers checked. With zero seen in N checks the 95% upper bound
// is 3/N (the rule of three). Cross-provider agreement cannot see a lie every provider tells together, so it bounds
// rho only between providers whose operators and software differ; it says nothing about one backend under two names.
import fs from 'node:fs';
import path from 'node:path';
const DIR = process.argv[2] || path.join(process.env.HOME, 'frccr-audit');
const rows = fs.readFileSync(path.join(DIR, 'summary.jsonl'), 'utf8').replace(/\0/g, '').split('\n').map((l) => l.trim()).filter(Boolean).map((l) => JSON.parse(l)); // a crash can leave a run of NUL bytes where a line was
const an = fs.existsSync(path.join(DIR, 'anomalies.jsonl')) ? fs.readFileSync(path.join(DIR, 'anomalies.jsonl'), 'utf8').trim().split('\n').filter(Boolean).map((l) => JSON.parse(l)) : [];
const names = [...new Set(rows.flatMap((r) => r.providers))];
// a disagreement is charged to the providers outside a strict majority; with no majority (two providers) to nobody,
// and counted as unattributed
const blame = (a) => {
  if (a.kind !== 'finalized_block_disagrees') return [];
  const g = {}; for (const [n, v] of Object.entries(a.views)) (g[JSON.stringify(v)] ??= []).push(n);
  const groups = Object.values(g).sort((x, y) => y.length - x.length);
  return groups[0].length > groups[1].length ? groups.slice(1).flat() : [];
};
const sum = (f) => rows.reduce((a, r) => a + (f(r) || 0), 0);
const rounds = sum((r) => r.rounds), compared = sum((r) => r.compared), rechecked = sum((r) => r.rechecked);
console.log(`${DIR}: ${rows[0]?.t?.slice(0, 16)} to ${rows.at(-1)?.t?.slice(0, 16)} UTC, ${rounds} rounds, providers ${names.join(', ')}`);
for (const n of names) {
  const reads = sum((r) => r.reads?.[n]), errs = sum((r) => r.errors?.[n]);
  // finalized answers judged: one Clock check and one block per round, plus its rechecks
  const judged = rounds * 2 + Math.round(rechecked / names.length);
  const wrong = an.filter((a) => a.provider === n || blame(a).includes(n)).length;
  const bound = wrong ? `${(wrong / judged).toExponential(2)} observed` : `< ${(3 / judged).toExponential(2)} (95%, none seen)`;
  console.log(`  ${n.padEnd(10)} reads ${reads}, unanswered ${errs} (${(100 * errs / Math.max(reads, 1)).toFixed(3)}%), finalized answers judged ${judged}, wrong ${wrong}: p ${bound}`);
}
const dis = an.filter((a) => a.kind === 'finalized_block_disagrees'), unattributed = dis.filter((a) => !blame(a).length).length;
console.log(`  cross-provider block comparisons ${compared}, disagreements ${dis.length}${unattributed ? ` (${unattributed} with no majority to say who was wrong)` : ''}`);
console.log('  a lie every provider tells together never shows as a disagreement: rho needs a node of our own, or providers on different clients');
const kinds = {}; for (const a of an) kinds[a.kind] = (kinds[a.kind] || 0) + 1;
if (an.length) console.log('  anomalies by kind', JSON.stringify(kinds), '(details in anomalies.jsonl)');
