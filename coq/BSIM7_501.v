(* BSIM7_501.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30920984956 ops=21627218 p=12 *)
Lemma bsim_501_00 : halts (TM_from_str "1RB1LF_1LC1RA_1RD1LC_1RC1RE_0RG0LB_0LD0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21627234). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56840812552 ops=22011940 p=12 *)
Lemma bsim_501_01 : halts (TM_from_str "1RB0LD_1RC1RE_1LD1RA_1LE0LC_0LF0RB_1LG0RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22011956). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56818813560 ops=22012047 p=12 *)
Lemma bsim_501_02 : halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_0LE0RA_1LF0RB_1RC---_1RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012063). vm_cast_no_check (eq_refl (Some true)). Qed.
