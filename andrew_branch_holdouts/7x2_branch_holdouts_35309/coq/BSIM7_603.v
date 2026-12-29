(* BSIM7_603.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20273279490 ops=1438636 p=6 *)
Lemma bsim_603_00 : halts (TM_from_str "1RB1RG_1RC0LF_1RD0RB_0RE0LE_1RF0RA_1LB0LF_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1438652). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=271509850824 ops=1439289 p=12 *)
Lemma bsim_603_01 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1439305). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=271509850826 ops=1439289 p=12 *)
Lemma bsim_603_02 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1439305). vm_cast_no_check (eq_refl (Some true)). Qed.
