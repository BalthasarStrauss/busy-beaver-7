(* BSIM7_013.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24721099434049 ops=24496209 p=12 *)
Lemma bsim_013_00 : halts (TM_from_str "1RB0RE_0RC0RG_1RD1RE_1LE1RF_1RA0LD_0LE1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24496225). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=30192498487 ops=24524294 p=12 *)
Lemma bsim_013_01 : ~ halts (TM_from_str "1RB1RF_1LC1RG_1LD1LB_1LE1LG_0RF0LB_---1RA_0LG0RB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 24524310). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=72383044103865 ops=24865654 p=12 *)
Lemma bsim_013_02 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_0LF0LG_0LD0RD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24865670). vm_cast_no_check (eq_refl (Some true)). Qed.
