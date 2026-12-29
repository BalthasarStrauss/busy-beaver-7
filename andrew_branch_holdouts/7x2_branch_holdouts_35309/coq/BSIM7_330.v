(* BSIM7_330.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68721575081 ops=651978 p=12 *)
Lemma bsim_330_00 : halts (TM_from_str "1RB1LE_0RC---_1RD0RG_1LE0LA_1LB0LF_1RG1LD_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651994). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68721575081 ops=651978 p=12 *)
Lemma bsim_330_01 : halts (TM_from_str "1RB1LE_0RC---_1RD0RG_1LE0LA_1RB0LF_1RG1LD_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651994). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27231244731 ops=658658 p=12 *)
Lemma bsim_330_02 : halts (TM_from_str "1RB---_1RC1LA_1LD0LC_1RE0LC_0RF0RD_0RG0RB_0LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 658674). vm_cast_no_check (eq_refl (Some true)). Qed.
