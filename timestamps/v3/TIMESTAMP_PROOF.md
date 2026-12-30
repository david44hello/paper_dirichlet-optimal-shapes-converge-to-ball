# Cryptographic Timestamp Proof — paper_dirichlet-optimal-shapes-converge-to-ball (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dirichlet-optimal-shapes-converge-to-ball (v3)`
- **Proof Package Generated:** `2026-12-30 12:45:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8d49f2df1610dc292658a1503d07c34dcd8026f6171c3878b78b4c6914cdc09e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 12:45:11 UTC** (signed by DigiCert, serial `0xF2B2F01E322771405EE74904E1EA6D2D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 12:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `dirichlet_optimal_shapes_converge_to_ball_v3.pdf` | 1,367,408 | `0c270fb5b7b4fd1c3ff3121bdf39eb985c52739e59fdb3fcb569c46a70458630` |
| `dirichlet_optimal_shapes_converge_to_ball_v3.tex` | 71,763 | `1da59608554fa56b6573fae838da939c74c99cc465585d80d363cb8523a90a3d` |
| `dirichlet_optimal_shapes_converge_to_ball_v3_source.zip` | 1,693,782 | `c66709f588d7d29b5b5ccc5683cf5ad95b3303995898f1d496a093c9fcb5c65c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8d49f2df1610dc292658a1503d07c34dcd8026f6171c3878b78b4c6914cdc09e`) at **`2026-12-30 12:45:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `dirichlet_optimal_shapes_converge_to_ball_v3.pdf.tsr` certifies `dirichlet_optimal_shapes_converge_to_ball_v3.pdf` (SHA-256 `0c270fb5b7b4fd1c3ff3121bdf39eb985c52739e59fdb3fcb569c46a70458630`) at **`2026-12-30 12:45:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8d49f2df1610dc292658a1503d07c34dcd8026f6171c3878b78b4c6914cdc09e`) — **Pending Bitcoin confirmation — submitted 2026-12-30 12:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `dirichlet_optimal_shapes_converge_to_ball_v3.pdf.ots` certifies `dirichlet_optimal_shapes_converge_to_ball_v3.pdf` (SHA-256 `0c270fb5b7b4fd1c3ff3121bdf39eb985c52739e59fdb3fcb569c46a70458630`) — **Pending Bitcoin confirmation — submitted 2026-12-30 12:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25791094
- **GitHub:** https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25791094`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_dirichlet-optimal-shapes-converge-to-ball (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `dirichlet_optimal_shapes_converge_to_ball_v3.pdf` and `dirichlet_optimal_shapes_converge_to_ball_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
