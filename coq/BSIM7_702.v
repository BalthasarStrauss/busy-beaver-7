(* BSIM7_702.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183336322722483 ops=33814785 p=7 *)
Lemma bsim_702_00 : halts (TM_from_str "1RB0LA_0RC1RD_0LD0RA_1LE0RF_1RA0LE_1RA0RG_1RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33814801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58152596267723 ops=33935870 p=12 *)
Lemma bsim_702_01 : halts (TM_from_str "1RB1RF_0RC1RE_1LD0RG_0LE0LD_1RA1LD_1RB---_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33935886). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=507661928693387 ops=34067916 p=10 *)
Lemma bsim_702_02 : halts (TM_from_str "1RB0LA_0RC1RC_0RD1RD_1LE1RB_0LA1LF_0LG1RA_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34067932). vm_cast_no_check (eq_refl (Some true)). Qed.
