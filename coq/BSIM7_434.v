(* BSIM7_434.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=207489058715 ops=53451484 p=12 *)
Lemma bsim_434_00 : halts (TM_from_str "1RB1LG_1LC1RF_1LA1RD_1RC1LE_---0LB_0RB1RD_0LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53451500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=222664622105 ops=65126033 p=12 *)
Lemma bsim_434_01 : halts (TM_from_str "1RB1LF_1LC---_1RA1LD_0RE1LF_0RC1RE_1RG0LA_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65126049). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5066549866006692 ops=79092563 p=12 *)
Lemma bsim_434_02 : halts (TM_from_str "1RB1RC_0RC1RD_1LD0LB_0LE1LG_1RF1LE_---0RA_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79092579). vm_cast_no_check (eq_refl (Some true)). Qed.
