(* BSIM7_329.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120260790330 ops=651976 p=12 *)
Lemma bsim_329_00 : halts (TM_from_str "1RB1RB_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651992). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68721575081 ops=651978 p=12 *)
Lemma bsim_329_01 : halts (TM_from_str "1RB1LE_0RC---_1RD0RG_1LE0LA_0LB0LF_1RG1LD_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651994). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68721575081 ops=651978 p=12 *)
Lemma bsim_329_02 : halts (TM_from_str "1RB1LE_0RC---_1RD0RG_1LE0LA_0RB0LF_1RG1LD_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651994). vm_cast_no_check (eq_refl (Some true)). Qed.
