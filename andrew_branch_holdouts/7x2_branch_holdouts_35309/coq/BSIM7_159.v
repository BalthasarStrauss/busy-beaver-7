(* BSIM7_159.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387669506 ops=478258 p=12 *)
Lemma bsim_159_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE1LG_0LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 478274). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387669506 ops=478258 p=12 *)
Lemma bsim_159_01 : halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE1LG_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 478274). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12004111855 ops=478714 p=12 *)
Lemma bsim_159_02 : halts (TM_from_str "1RB1RG_1RC0LE_1RD1LF_1RE0RF_1LB1LE_---1RA_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 478730). vm_cast_no_check (eq_refl (Some true)). Qed.
