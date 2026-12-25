(* BSIM7_834.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104242317298805 ops=43882488 p=12 *)
Lemma bsim_834_00 : halts (TM_from_str "1RB1LE_1RC0RC_0RD0RC_1LE1LB_0LF0LG_1LA0RD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43882504). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156412273743147 ops=43889323 p=12 *)
Lemma bsim_834_01 : halts (TM_from_str "1RB0LG_0LC---_1LF1RD_1LE0RD_0RC0LC_1RD0LA_1RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43889339). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4965058748801 ops=43890277 p=12 *)
Lemma bsim_834_02 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0LB1RG_0LF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
