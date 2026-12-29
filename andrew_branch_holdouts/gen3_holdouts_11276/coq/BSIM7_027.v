(* BSIM7_027.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 27) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13235347723 ops=300567 p=12 *)
Lemma bsim_027_00 : halts (TM_from_str "1RB0LA_1LC1RD_1RG1LA_1RF0RE_1LB0RC_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347719 ops=300567 p=12 *)
Lemma bsim_027_01 : halts (TM_from_str "1RB0LA_1LC1RD_1RG1LA_1RF0RE_1LB0RC_1RA0RF_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13235347719 ops=300567 p=12 *)
Lemma bsim_027_02 : halts (TM_from_str "1RB0LA_1LC1RD_1RG1LA_1RF0RE_1LB0RC_1RA0RF_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
