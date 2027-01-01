# Check that the deployed program is this code

The FR-CCR program is built reproducibly: compile this repository inside Solana's official build image and you get
the exact bytes that are deployed. You need Docker and
[`solana-verify`](https://github.com/solana-foundation/solana-verifiable-build).

| Program | Address (devnet) |
|---|---|
| FR-CCR | `678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe` |

1. The hash of what is deployed:

   ```sh
   solana-verify -u devnet get-program-hash 678bTbvbirVyS7wgcpARR2jkMN4B2bjoBPujw6MoVgLe
   ```

2. The hash of what this code builds, from the repository root:

   ```sh
   solana-verify build --base-image solanafoundation/solana-verifiable-build:4.4.2 --arch v3 --library-name frccr
   solana-verify get-executable-hash target/deploy/frccr.so
   ```

The two should be equal. Since 1 January 2027 devnet runs the build whose hash starts `12af4797`. If they are not
equal, please report it (see [SECURITY.md](../SECURITY.md)).

`Cargo.lock` pins every dependency. The build uses only `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`, `crates/`
and `programs/`.

## The mainnet build

Mainnet is built with the `mainnet` feature (`cargo build-sbf --arch v3 --features=mainnet`, for `programs/frccr` and
`programs/frccr-fast`). That build registers only accounts whose cluster tag is SHA-256("solana-mainnet"), and it never
gives the local test tag its 30-slot recovery wait. Test and devnet builds leave the feature off, so the end-to-end
suites can still run the recovery and heir scenarios in seconds. A verified mainnet build names the feature in its
build command, so anyone can check which one is deployed.
