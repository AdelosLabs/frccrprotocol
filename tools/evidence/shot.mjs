// Render a saved test log as a terminal-style PNG for evidence folders and posts. No dependencies: headless
// chromium draws a generated HTML page. Secrets are masked again here, whatever the log already did.
//   node tools/evidence/shot.mjs <log> <out.png> "<title>"
//   node tools/evidence/shot.mjs --url <https://...> <out.png>       (a page, e.g. an explorer transaction)
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';

const CHROME = process.env.CHROME || '/usr/bin/chromium';
const mask = (s) => s.replace(/api-key=[^&\s"']+/gi, 'api-key=***').replace(/\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b/gi, '***')
  .replace(/\/home\/[^/\s]+/g, '~');
const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const shoot = (target, out, w, h, wait) => execFileSync(CHROME, ['--headless=new', '--no-sandbox', '--hide-scrollbars',
  '--disable-gpu', `--window-size=${w},${h}`, `--virtual-time-budget=${wait}`, `--screenshot=${path.resolve(out)}`, target], { stdio: 'pipe' });

const a = process.argv.slice(2);
if (a[0] === '--url') {
  shoot(a[1], a[2], 1400, 1100, 15000);
} else {
  const [log, out, title = path.basename(log)] = a;
  const lines = mask(fs.readFileSync(log, 'utf8')).replace(/\x1b\[[0-9;]*m/g, '').replace(/\s+$/, '').split('\n');
  const color = (l) => /^\s*(PASS|ok)\b|"failed": 0/.test(l) ? 'ok' : /\b(FAIL|ERR|error)\b/i.test(l) ? 'bad' : '';
  const body = lines.map((l) => `<div class="${color(l)}">${esc(l) || '&nbsp;'}</div>`).join('');
  const html = `<!DOCTYPE html><meta charset="utf-8"><style>
    body{margin:0;background:#0f1412;font:14px/1.5 'DejaVu Sans Mono',monospace;color:#d8e2dc}
    header{padding:18px 24px 10px;color:#7fb8a4;font-weight:bold}
    header span{color:#6b7a73;font-weight:normal;margin-left:12px}
    main{padding:0 24px 24px;white-space:pre} .ok{color:#8fd19e} .bad{color:#f08c8c}</style>
    <header>${esc(title)}<span>rendered ${new Date().toISOString().slice(0, 16).replace('T', ' ')} UTC</span></header><main>${body}</main>`;
  const tmp = path.join(fs.mkdtempSync(path.join(os.tmpdir(), 'shot-')), 'p.html');
  fs.writeFileSync(tmp, html);
  const width = Math.min(1800, Math.max(900, 24 * 2 + 8.45 * Math.max(...lines.map((l) => l.length))));
  shoot(`file://${tmp}`, out, Math.ceil(width), 110 + lines.length * 21 + 40, 500);
  fs.rmSync(path.dirname(tmp), { recursive: true });
}
console.log('wrote', a[0] === '--url' ? a[2] : a[1]);
