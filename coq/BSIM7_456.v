(* BSIM7_456.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177652737234222 ops=51504436 p=6 *)
Lemma bsim_456_00 : halts (TM_from_str "1RB0RD_1RC1LC_1RD0LD_1LE1RG_1RF0LE_0RC1RF_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 51504452). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=139675694221462 ops=58224887 p=12 *)
Lemma bsim_456_01 : halts (TM_from_str "1RB1LB_1RC0RC_1LD1RB_1RG0LE_1LG1LF_1LD1RF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58224903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22141188817509 ops=60346226 p=6 *)
Lemma bsim_456_02 : halts (TM_from_str "1RB---_1LC1LB_1RF0RD_0LG0LE_1LB1RC_1RG1RD_1RA0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 60346242). vm_cast_no_check (eq_refl (Some true)). Qed.
