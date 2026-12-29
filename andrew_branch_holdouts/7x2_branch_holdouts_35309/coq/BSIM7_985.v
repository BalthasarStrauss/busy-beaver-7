(* BSIM7_985.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203906429161 ops=1940253 p=12 *)
Lemma bsim_985_00 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203905604755 ops=1940253 p=12 *)
Lemma bsim_985_01 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203906429161 ops=1940253 p=12 *)
Lemma bsim_985_02 : halts (TM_from_str "1RB1LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940269). vm_cast_no_check (eq_refl (Some true)). Qed.
