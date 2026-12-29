(* BSIM7_773.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904597729 ops=1526277 p=12 *)
Lemma bsim_773_00 : halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE0RG_---0LA_1RD1LA_1RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684492277 ops=1526277 p=12 *)
Lemma bsim_773_01 : halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE0RG_---0LA_1RD1LE_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597729 ops=1526277 p=12 *)
Lemma bsim_773_02 : halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE0RG_---0LA_1RD1LE_1RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
