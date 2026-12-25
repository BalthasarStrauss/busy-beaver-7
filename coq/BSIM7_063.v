(* BSIM7_063.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 63) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156729276118 ops=58399245 p=12 *)
Lemma bsim_063_00 : halts (TM_from_str "1RB1LC_1LA1RB_0LD0RE_1RD1RB_1LF1RC_1LG0LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58399261). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=464242280140855 ops=58808643 p=12 *)
Lemma bsim_063_01 : halts (TM_from_str "1RB1LA_1LC1RB_1LD0RC_0LE1RA_1LF1RF_0LG---_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58808659). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=392651763469851 ops=60453089 p=12 *)
Lemma bsim_063_02 : halts (TM_from_str "1RB1RA_0RC1RD_0LD0RF_1LE0RG_1RF0LE_1RA1RD_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60453105). vm_cast_no_check (eq_refl (Some true)). Qed.
