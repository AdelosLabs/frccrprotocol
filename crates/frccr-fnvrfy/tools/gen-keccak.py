#!/usr/bin/env python3
"""Print keccak::round: one Keccak-f[1600] round from state `a` into state `e`, output row by row, on a state whose
lanes in MASK are held complemented ("lane complementing", Bertoni et al., Keccak implementation overview 2.2).

Each output row needs five lanes after theta, rho and pi; they are read, xored with theta's column value, rotated,
and combined by chi straight away, so only one row is live at a time (the VM has ten registers for 25 lanes).

The VM has no and-not, so chi's ~b1 & b2 costs a NOT on a plain state: 25 a round. With some lanes complemented, most
outputs can be written with and/or on the stored values instead. For each output the formula is chosen here by truth
table (fewest NOTs), so nothing is transcribed by hand; MASK was found by a local search and needs 6 NOTs a round.
tests/keccak.rs checks the result against the loop form of FIPS 202.
"""
import itertools

RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
MASK = [1, 2, 6, 10, 11, 15, 17, 22]
m = [1 if i in MASK else 0 for i in range(25)]
# pi moves lane (x, y) to (y, 2x + 3y); invert it: the source of every destination lane
src = {}
for x in range(5):
    for y in range(5):
        src[y + 5 * ((2 * x + 3 * y) % 5)] = (x, y)
# complement flags: theta's column parity and d inherit the parity of complemented lanes in their columns
cf = [sum(m[x + 5 * y] for y in range(5)) & 1 for x in range(5)]
df = [cf[(x + 4) % 5] ^ cf[(x + 1) % 5] for x in range(5)]


def chi(f0, f1, f2, g):
    """Cheapest (nots, not_u, not_v, op, not_out) giving e = b0 ^ (~b1 & b2), from B = b ^ f, stored as E = e ^ g."""
    best = None
    for nu, nv, op in itertools.product([0, 1], [0, 1], ["&", "|"]):
        for comp in (0, 1):
            if all(((b1 ^ f1 ^ nu) & (b2 ^ f2 ^ nv) if op == "&" else (b1 ^ f1 ^ nu) | (b2 ^ f2 ^ nv))
                   == (((1 - b1) & b2) ^ comp) for b1, b2 in itertools.product([0, 1], [0, 1])):
                k = f0 ^ g ^ comp
                c = (nu + nv + k, nu, nv, op, k)
                if best is None or c < best: best = c
    return best


out = ["// not inlined: LLVM would lift both states into 50 values and spill them; through pointers each lane is",
       "// loaded when it is used", "#[inline(never)]", "#[rustfmt::skip]",
       "fn round(a: &[u64; 25], e: &mut [u64; 25], rc: u64) {", "    // theta's column parities and the value each column takes"]
out += [f"    let c{x} = a[{x}] ^ a[{x+5}] ^ a[{x+10}] ^ a[{x+15}] ^ a[{x+20}];" for x in range(5)]
out += [f"    let d{x} = c{(x+4)%5} ^ c{(x+1)%5}.rotate_left(1);" for x in range(5)]
# hide the lanes already read, so each row reloads its five instead of keeping all 25 alive (and spilled)
out.append("    let a = core::hint::black_box(a);")
nots = 0
for Y in range(5):
    out.append(f"    // output row {Y}: theta, rho and pi into b, then chi" + (" and iota" if Y == 0 else ""))
    fl = []
    for X in range(5):
        x, y = src[X + 5 * Y]
        r = RHO[x + 5 * y]
        fl.append(m[x + 5 * y] ^ df[x])
        lane = f"a[{x + 5*y}] ^ d{x}"
        out.append(f"    let b{X} = ({lane}).rotate_left({r});" if r else f"    let b{X} = {lane};")
    for X in range(5):
        n, nu, nv, op, k = chi(fl[X], fl[(X + 1) % 5], fl[(X + 2) % 5], m[X + 5 * Y])
        nots += n
        u = ("!" if nu else "") + f"b{(X+1)%5}"
        v = ("!" if nv else "") + f"b{(X+2)%5}"
        expr = f"b{X} ^ ({u} {op} {v})"
        if k: expr = f"!({expr})"
        if Y == 0 and X == 0: expr += " ^ rc"
        out.append(f"    e[{X + 5*Y}] = {expr};")
out.append("}")
out.append("")
out.append("/// The lanes held complemented between rounds (see `round`).")
out.append(f"const MASK: [usize; {len(MASK)}] = {MASK};")
print("\n".join(out))
import sys
print(f"// {nots} NOTs a round", file=sys.stderr)
