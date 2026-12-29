(* BSIM7_029.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 29) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12217145466 ops=300567 p=12 *)
Lemma bsim_029_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB1RB_1RA0RG_0LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12217145465 ops=300567 p=12 *)
Lemma bsim_029_01 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB1RB_1RA0RG_0LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12217145467 ops=300567 p=12 *)
Lemma bsim_029_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB1RB_1RA0RG_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
