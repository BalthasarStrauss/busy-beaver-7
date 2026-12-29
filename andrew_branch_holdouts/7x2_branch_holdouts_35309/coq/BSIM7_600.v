(* BSIM7_600.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102783401022 ops=1413990 p=12 *)
Lemma bsim_600_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RC_0LG---_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102783401020 ops=1413990 p=12 *)
Lemma bsim_600_01 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RC_0LG---_0LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128479031768 ops=1413990 p=12 *)
Lemma bsim_600_02 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LG_1RF0RC_0LC0RC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414006). vm_cast_no_check (eq_refl (Some true)). Qed.
