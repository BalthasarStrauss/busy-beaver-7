(* BSIM7_381.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=370933157078 ops=75801042 p=12 *)
Lemma bsim_381_00 : halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RE1RD_0RF1RC_1LF0LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75801058). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=371119193515 ops=77358177 p=12 *)
Lemma bsim_381_01 : halts (TM_from_str "1RB0RE_0RC0LD_1RD1LE_1LB1RF_1LC0LD_0RG0LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77358193). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=376814517702 ops=91816862 p=12 *)
Lemma bsim_381_02 : halts (TM_from_str "1RB1RE_1LC0RA_1LD1LC_1RE1LG_1RA0LF_0LB1LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 91816878). vm_cast_no_check (eq_refl (Some true)). Qed.
