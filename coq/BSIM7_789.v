(* BSIM7_789.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7313855028237 ops=20517163 p=10 *)
Lemma bsim_789_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0RA_1LA1LE_1LD0LD_1LC0LG_0RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20517179). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140737589024008 ops=20534692 p=12 *)
Lemma bsim_789_01 : halts (TM_from_str "1RB1LC_1LC1RF_1RB1LD_0LE0LG_0RB1RC_1RD0RB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20534708). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23354545240930 ops=20717306 p=12 *)
Lemma bsim_789_02 : halts (TM_from_str "1RB1RE_1LC1RD_1LA0LB_0RB1RD_0LF0LA_---0LG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717322). vm_cast_no_check (eq_refl (Some true)). Qed.
