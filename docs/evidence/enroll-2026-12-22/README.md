# Enrollment cost on a local validator, 22 December 2026

`client/test-enroll.mjs` against Agave 4.4.2 (`scripts/localnet.sh` with the enrollment program at
7NhXhuVfq7ooSXV5MEauByyuex32NLQesgNixv6gV9TV), built from commit c60865b in the public repository (enrollment program
last changed in the client-side prefunded-entry fix, b336ec8 in the public repository). frccr_enroll.so sha256 starts b6e731edbb816ac5.

All checks pass (run-localnet.log), including the two prefunded-entry attacks. Enrollment alone costs
7071 compute units in one transaction and writes a 112-byte entry.

The 5,640 compute units recorded when the registry was added on 10 December were measured before the prefunded-entry
fix, which added the path that takes over an address a stranger has funded; that figure is superseded.
