(* BSIM7_661.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122461042 ops=1507562 p=12 *)
Lemma bsim_661_00 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184682570488 ops=1507562 p=12 *)
Lemma bsim_661_01 : halts (TM_from_str "1RB1RE_1LC0RG_1LD1RC_1LC0RA_1LF1RD_0LA0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184682570488 ops=1507562 p=12 *)
Lemma bsim_661_02 : halts (TM_from_str "1RB1RE_1LC0RG_1LD1RC_1LC0RA_1LF1RD_0LA0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
