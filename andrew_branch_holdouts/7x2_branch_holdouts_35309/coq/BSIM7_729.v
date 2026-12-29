(* BSIM7_729.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92343527413 ops=1507565 p=12 *)
Lemma bsim_729_00 : halts (TM_from_str "1RB0RA_1LC0RA_---0RD_1RA1LE_0LF0LG_1LD1RB_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342886803 ops=1507565 p=12 *)
Lemma bsim_729_01 : halts (TM_from_str "1RB0RA_1LC0RA_---0RD_1RB1LE_0LF0LG_1LD0RG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343527413 ops=1507565 p=12 *)
Lemma bsim_729_02 : halts (TM_from_str "1RB0RA_1LC0RA_---0RD_1RB1LE_0LF0LG_1LD1RB_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.
