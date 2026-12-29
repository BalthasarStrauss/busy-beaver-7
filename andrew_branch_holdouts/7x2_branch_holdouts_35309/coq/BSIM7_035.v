(* BSIM7_035.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 35) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12217145483 ops=300567 p=12 *)
Lemma bsim_035_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RG0RE_1LB1RF_0LD1RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12217145481 ops=300567 p=12 *)
Lemma bsim_035_01 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RG0RE_1LB1RF_0RB1RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12217145480 ops=300567 p=12 *)
Lemma bsim_035_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RG0RE_1LB1RF_0RC1RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 300583). vm_cast_no_check (eq_refl (Some true)). Qed.
