(* BSIM7_157.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17022931858 ops=573829 p=8 *)
Lemma bsim_157_00 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17041147594 ops=574237 p=8 *)
Lemma bsim_157_01 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 574253). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17114462995 ops=575639 p=8 *)
Lemma bsim_157_02 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 575655). vm_cast_no_check (eq_refl (Some true)). Qed.
