# Wraps real command output in a terminal-style page. Usage: python3 term.py title cmd in.txt out.html
import html, sys
title, cmd, src, out = sys.argv[1:5]
prompt = sys.argv[5] if len(sys.argv) > 5 else "root@vultr:~# "
body = open(src).read()
def color(line):
    e = html.escape(line)
    if any(k in line for k in ('SUCCESSFUL', 'exit 0', 'Finished', 'verified harnesses', ' 0 ')): return f'<span class=ok>{e}</span>'
    if 'FAILED' in line or 'Failed' in line: return f'<span class=bad>{e}</span>'
    return e
lines = '\n'.join(color(l) for l in body.rstrip('\n').split('\n'))
open(out, 'w').write(f'''<!doctype html><meta charset=utf-8><style>
body{{margin:0;background:#e9e7e1;font-family:ui-monospace,"JetBrains Mono",Menlo,monospace;padding:28px}}
.win{{background:#15171b;border-radius:10px;box-shadow:0 8px 30px #0003;overflow:hidden;max-width:1140px}}
.bar{{background:#24272d;color:#a9adb5;font-size:13px;padding:10px 14px;display:flex;gap:8px;align-items:center}}
.dot{{width:11px;height:11px;border-radius:50%;background:#555a63}}
.t{{margin-left:10px}}
pre{{margin:0;padding:18px 20px;color:#d8dbe0;font-size:13.5px;line-height:1.5;white-space:pre-wrap;word-break:break-word}}
.p{{color:#7fb4ff}} .ok{{color:#8fd19e}} .bad{{color:#f08c8c}}
</style><div class=win><div class=bar><span class=dot></span><span class=dot></span><span class=dot></span><span class=t>{html.escape(title)}</span></div>
<pre><span class=p>{html.escape(prompt)}</span>{html.escape(cmd)}
{lines}</pre></div>''')
