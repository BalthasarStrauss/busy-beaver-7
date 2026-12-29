(* BSIM7_601.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128479031770 ops=1413990 p=12 *)
Lemma bsim_601_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LG_1RF0RC_0LC1RD_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128479031770 ops=1413990 p=12 *)
Lemma bsim_601_01 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LG_1RF0RC_0LC1RE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128483421724 ops=1413997 p=12 *)
Lemma bsim_601_02 : halts (TM_from_str "1RB0RC_0LC0RC_1LF1LD_1RE1LF_0RC0RE_0LA0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414013). vm_cast_no_check (eq_refl (Some true)). Qed.
