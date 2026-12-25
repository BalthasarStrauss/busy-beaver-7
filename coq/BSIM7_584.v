(* BSIM7_584.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=360703703672 ops=52705005 p=12 *)
Lemma bsim_584_00 : halts (TM_from_str "1RB0LC_1LA1LF_0RD1RC_1RE0RG_1LA1LE_---0RC_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52705021). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72273187449 ops=52859653 p=12 *)
Lemma bsim_584_01 : halts (TM_from_str "1RB1LF_1LC1LG_1LD1LB_1RE0LF_0RF0RA_1LD1RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52859669). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=162578219048 ops=52976665 p=12 *)
Lemma bsim_584_02 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_0LE0LG_1LF1LF_0LB0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52976681). vm_cast_no_check (eq_refl (Some true)). Qed.
