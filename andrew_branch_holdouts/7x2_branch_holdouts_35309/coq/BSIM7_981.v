(* BSIM7_981.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152930543244 ops=1940253 p=12 *)
Lemma bsim_981_00 : halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LE0RC_1LB0RF_1LG---_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203906429154 ops=1940253 p=12 *)
Lemma bsim_981_01 : halts (TM_from_str "1RB1LF_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203905604750 ops=1940253 p=12 *)
Lemma bsim_981_02 : halts (TM_from_str "1RB1LF_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940269). vm_cast_no_check (eq_refl (Some true)). Qed.
