(* BSIM7_18145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=10315258064 ops=864059 p=8 *)
Lemma bsim_18145_00 : ~ halts (TM_from_str "1RB0LD_1RC0RE_1LD1RF_1LA1LD_1LF0RA_0RG1LC_---1RE") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 864075). vm_cast_no_check (eq_refl (Some false)). Qed.
