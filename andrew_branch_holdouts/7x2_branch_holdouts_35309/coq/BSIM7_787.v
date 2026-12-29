(* BSIM7_787.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905718801 ops=1526277 p=12 *)
Lemma bsim_787_00 : halts (TM_from_str "1RB1LD_1LC0RG_---0LD_1RE0LD_1RF1RC_0LA0LB_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=215465507927 ops=1526277 p=12 *)
Lemma bsim_787_01 : halts (TM_from_str "1RB1LD_1LC0RG_0LB1RA_---0LE_1RF0LE_0RC1RD_1LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184685613379 ops=1526277 p=12 *)
Lemma bsim_787_02 : halts (TM_from_str "1RB1LD_1LC0RG_0LB1RA_---0LE_1RF0LE_0RC1RD_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
