(* BSIM7_648.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92343527410 ops=1507562 p=12 *)
Lemma bsim_648_00 : halts (TM_from_str "1RB0RF_0RC0RA_1RD1LF_1LE1RB_1LF0LE_0RG0LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343527410 ops=1507562 p=12 *)
Lemma bsim_648_01 : halts (TM_from_str "1RB0RF_0RC0RA_1RD1LF_1LE1RB_1LF0LE_1RG0LE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342406330 ops=1507562 p=12 *)
Lemma bsim_648_02 : halts (TM_from_str "1RB0RF_0RC0RA_1RD1LF_1LE1RB_1LF0LE_1RG0LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
