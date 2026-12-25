(* BSIM7_115.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=607790057009970 ops=79852890 p=10 *)
Lemma bsim_115_00 : halts (TM_from_str "1RB1RE_1RC0RA_1LD0RB_0RA0LC_0LF0RF_1RB0LG_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 79852906). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50751365394933 ops=83286149 p=12 *)
Lemma bsim_115_01 : halts (TM_from_str "1RB0LB_0LC0RE_1LA0RD_1RE1RF_1LB1RC_1RD1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83286165). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=220757594079 ops=83485488 p=12 *)
Lemma bsim_115_02 : halts (TM_from_str "1RB1LA_1LA0RC_1LD1RC_1LF0LE_1LC1LA_---0LG_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83485504). vm_cast_no_check (eq_refl (Some true)). Qed.
