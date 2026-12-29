(* BSIM7_026.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 26) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13235347703 ops=300567 p=12 *)
Lemma bsim_026_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347702 ops=300567 p=12 *)
Lemma bsim_026_01 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347701 ops=300567 p=12 *)
Lemma bsim_026_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
