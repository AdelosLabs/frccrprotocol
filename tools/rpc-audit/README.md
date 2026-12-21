# RPC audit

Measures how often an RPC provider's finalized answers are wrong, for `p` in `docs/PROVIDER-MODEL.md`.

```sh
AUDIT_RPCS="helius=https://...,triton=https://..." AUDIT_DIR=~/frccr-audit node tools/rpc-audit/audit.mjs
node tools/rpc-audit/report.mjs ~/frccr-audit
```

Checks, every `AUDIT_EVERY_S` (default 20 s): the finalized slot never goes back; the `Clock` sysvar read at finalized
matches the claimed context slot; one finalized block agrees across providers (a slot one calls skipped holds no block
at another); the same block is unchanged after `AUDIT_RECHECK_S` (default an hour). Unanswered reads are counted
apart from wrong ones. Providers are logged by name only, never by URL. Tested against a stub provider that rewrites
block hashes and context slots: both are reported in the first round.

What it cannot measure: a lie that every configured provider tells together (`ρ`). That needs a validator or RPC node
we run, or providers on different clients (Agave and Firedancer).

Running locally since 13 Dec 2026 with Helius, Alchemy and QuickNode on mainnet (PID in `~/frccr-audit/audit.pid`; restart with `bash ~/frccr-audit/start.sh`, stop with `kill $(cat ~/frccr-audit/audit.pid)`).
