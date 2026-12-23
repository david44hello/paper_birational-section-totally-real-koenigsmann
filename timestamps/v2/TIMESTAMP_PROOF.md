# Cryptographic Timestamp Proof — paper_birational-section-totally-real-koenigsmann (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_birational-section-totally-real-koenigsmann (v2)`
- **Proof Package Generated:** `2026-12-23 11:34:43 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6a59d68ca4853604f13e173aee5e4645c96c47584bfa235da3e4d9402c4e8f6f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:34:42 UTC** (signed by DigiCert, serial `0xDA4FFA158EFA9E6D8A64A88101B5C6BD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:34 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `birational_section_totally_real_koenigsmann_v2_frozen.pdf` | 608,401 | `80e9d263cabf601b84c28dab1233d903ab80cb6b25fa34549dd012e1660707b1` |
| `birational_section_totally_real_koenigsmann_v2.tex` | 98,278 | `bf0b1b1167f9879c991a61ee6293329a9649e830a9b430111a68193d5ebfc9c6` |
| `birational_section_totally_real_koenigsmann_v2_source.zip` | 33,701 | `ed306394420cca8765d3a12846fcfee1fb7fbd4eb780df2783cbd71e689233a5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6a59d68ca4853604f13e173aee5e4645c96c47584bfa235da3e4d9402c4e8f6f`) at **`2026-12-23 11:34:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `birational_section_totally_real_koenigsmann_v2_frozen.pdf.tsr` certifies `birational_section_totally_real_koenigsmann_v2_frozen.pdf` (SHA-256 `80e9d263cabf601b84c28dab1233d903ab80cb6b25fa34549dd012e1660707b1`) at **`2026-12-23 11:34:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6a59d68ca4853604f13e173aee5e4645c96c47584bfa235da3e4d9402c4e8f6f`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `birational_section_totally_real_koenigsmann_v2_frozen.pdf.ots` certifies `birational_section_totally_real_koenigsmann_v2_frozen.pdf` (SHA-256 `80e9d263cabf601b84c28dab1233d903ab80cb6b25fa34549dd012e1660707b1`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25562913
- **GitHub:** https://github.com/david44hello/paper_birational-section-totally-real-koenigsmann/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25562913`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_birational-section-totally-real-koenigsmann/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_birational-section-totally-real-koenigsmann`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_birational-section-totally-real-koenigsmann (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `birational_section_totally_real_koenigsmann_v2_frozen.pdf` and `birational_section_totally_real_koenigsmann_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
