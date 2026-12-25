(* BSIM7_694.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212738408844114 ops=29917742 p=12 *)
Lemma bsim_694_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1LE0LE_0LF1RE_1LG0RF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29917758). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48382595530303 ops=30001632 p=12 *)
Lemma bsim_694_01 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_0LA0RA_1LD0LF_0LF0LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30001648). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75848550892 ops=30036483 p=12 *)
Lemma bsim_694_02 : halts (TM_from_str "1RB1LG_0RC---_1RD0RF_0LE1RC_0LA1LD_1RG1RA_1LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30036499). vm_cast_no_check (eq_refl (Some true)). Qed.
