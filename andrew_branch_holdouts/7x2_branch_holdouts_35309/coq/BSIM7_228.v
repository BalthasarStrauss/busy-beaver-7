(* BSIM7_228.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387821904 ops=490960 p=12 *)
Lemma bsim_228_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0RC_0RE0LG_0LF0RA_1LG1LE_0LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490976). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387821904 ops=490960 p=12 *)
Lemma bsim_228_01 : halts (TM_from_str "1RB---_1RC1LF_1RD0RC_0RE0LG_0LF1RA_1LG1LE_0LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490976). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12388888763 ops=490976 p=12 *)
Lemma bsim_228_02 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG1LE_0LF---_1LC0LE_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490992). vm_cast_no_check (eq_refl (Some true)). Qed.
