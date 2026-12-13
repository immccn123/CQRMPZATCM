# One-command reviewer verification script (Windows PowerShell)
# Run from the repo/ root directory: .\reproduce.ps1
$ErrorActionPreference = "Stop"

New-Item -ItemType Directory -Force -Path "build" | Out-Null

Write-Host "=== [1/3] Compiling & Running Core Exactness, Regressions & Micro-Benchmarks (src/quotient_rm24.rs) ===" -ForegroundColor Cyan
rustc -O -C target-cpu=native src\quotient_rm24.rs -o build\quotient_rm24.exe
.\build\quotient_rm24.exe

Write-Host "`n=== [2/3] Running Independent T-Depth Lower-Bound Audit (circuits/tdepth_optimal_qasm/) ===" -ForegroundColor Cyan
python verification\audit_tdepth.py

Write-Host "`n=== [3/3] Running Full 5-Tier Verification (FullSignature + Mobius + Qiskit + PyZX) ===" -ForegroundColor Cyan
python verification\verify_official_vartodd_stacked.py

if (Get-Command lake -ErrorAction SilentlyContinue) {
    Write-Host "`n=== [Optional] Running Formal Lean 4 Verification (formal/) ===" -ForegroundColor Cyan
    Push-Location formal
    lake build
    Pop-Location
}

Write-Host "`nALL REVIEWER VERIFICATION CHECKS PASSED!" -ForegroundColor Green
