# Cryptographic Timestamp Proof — paper_dirichlet-optimal-shapes-converge-to-ball (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_dirichlet-optimal-shapes-converge-to-ball (v1)`
- **Proof Package Generated:** `2026-12-24 05:00:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4597660be6801472057b63fd1ec49218667081f7b24680b61a45b808af31e017`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:00:15 UTC** (signed by DigiCert, serial `0x812F85AA2A52CE88801E4059896D2368`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `dirichlet_optimal_shapes_converge_to_ball_v1.pdf` | 418,852 | `e0c852ec91170342f4349dd8c34e967e2ab337c1260332ed747470a9e1457f21` |
| `dirichlet_optimal_shapes_converge_to_ball_v1.tex` | 47,975 | `4e5f54dcfcc08ff4da2580236daa148adebc208bb8718ea65f84b3c0c499bc6e` |
| `dirichlet_optimal_shapes_converge_to_ball_v1_source.zip` | 15,964 | `771decd866e227c155f8ec74310ed3823b4d2b3b50662074300e6ce9ba73f898` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4597660be6801472057b63fd1ec49218667081f7b24680b61a45b808af31e017`) at **`2026-12-24 05:00:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `dirichlet_optimal_shapes_converge_to_ball_v1.pdf.tsr` certifies `dirichlet_optimal_shapes_converge_to_ball_v1.pdf` (SHA-256 `e0c852ec91170342f4349dd8c34e967e2ab337c1260332ed747470a9e1457f21`) at **`2026-12-24 05:00:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4597660be6801472057b63fd1ec49218667081f7b24680b61a45b808af31e017`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `dirichlet_optimal_shapes_converge_to_ball_v1.pdf.ots` certifies `dirichlet_optimal_shapes_converge_to_ball_v1.pdf` (SHA-256 `e0c852ec91170342f4349dd8c34e967e2ab337c1260332ed747470a9e1457f21`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25588727
- **GitHub:** https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25588727`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_dirichlet-optimal-shapes-converge-to-ball (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `dirichlet_optimal_shapes_converge_to_ball_v1.pdf` and `dirichlet_optimal_shapes_converge_to_ball_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
