(* BSIM7_028.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 28) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13235347703 ops=300567 p=12 *)
Lemma bsim_028_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347717 ops=300567 p=12 *)
Lemma bsim_028_01 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347701 ops=300567 p=12 *)
Lemma bsim_028_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
