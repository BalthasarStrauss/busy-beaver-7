(* BSIM7_482.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46362234840707 ops=28229155 p=12 *)
Lemma bsim_482_00 : halts (TM_from_str "1RB0RF_0RC1RE_1LD0RG_0LE0LD_1RA1LD_0LA---_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28229171). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37401717565 ops=32437162 p=12 *)
Lemma bsim_482_01 : halts (TM_from_str "1RB0LE_1LC1RG_1LD1RC_0LD1LA_1RF1LE_1LE0RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437178). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=149099079041323 ops=39012674 p=10 *)
Lemma bsim_482_02 : halts (TM_from_str "1RB---_1RC1RG_0RD0RE_1LC0LE_0LF0RF_1RA1LB_1LG0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39012690). vm_cast_no_check (eq_refl (Some true)). Qed.
