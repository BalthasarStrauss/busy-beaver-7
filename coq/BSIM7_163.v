(* BSIM7_163.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156729302872 ops=58968906 p=12 *)
Lemma bsim_163_00 : halts (TM_from_str "1RB1RD_0LC1RC_1RA1LC_0LB0LE_1RF1LD_1RG0RC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58968922). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=304110612102529 ops=94601632 p=4 *)
Lemma bsim_163_01 : halts (TM_from_str "1RB0LB_0RC0RB_1LD0RD_0LE0LF_1LF1RF_1LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 94601648). vm_cast_no_check (eq_refl (Some true)). Qed.
