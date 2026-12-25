(* BSIM7_041.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 41) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100918225150887 ops=42015241 p=12 *)
Lemma bsim_041_00 : halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE0LG_1RF0RF_0RC1RE_0LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42015257). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=200777977768104 ops=42239665 p=10 *)
Lemma bsim_041_01 : halts (TM_from_str "1RB1RC_0RC0LD_1LD0RD_0LE0RE_1RA0LF_0LB1LG_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42239681). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=172366890048415 ops=42622086 p=12 *)
Lemma bsim_041_02 : halts (TM_from_str "1RB1LC_1LA1RE_0LD1LF_1LA0LB_1RB0RB_1LG1LA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42622102). vm_cast_no_check (eq_refl (Some true)). Qed.
