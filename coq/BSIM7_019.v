(* BSIM7_019.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 19) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19992114055095 ops=27139717 p=12 *)
Lemma bsim_019_00 : halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RA0LB_1RF0LD_1RB0RF_1RG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90280178940 ops=27228239 p=12 *)
Lemma bsim_019_01 : halts (TM_from_str "1RB0RB_1LC1LF_1RD0LB_0LF1LE_---0RB_1RG1LD_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27228255). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61025659950023 ops=27482801 p=10 *)
Lemma bsim_019_02 : halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC1LF_1RA0RG_0LC1LB_---0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27482817). vm_cast_no_check (eq_refl (Some true)). Qed.
