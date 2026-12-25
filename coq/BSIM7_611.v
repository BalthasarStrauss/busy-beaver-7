(* BSIM7_611.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=295482308228 ops=62978807 p=12 *)
Lemma bsim_611_00 : halts (TM_from_str "1RB1LF_1LC1LG_1LE0LD_1LC1RG_1RA---_1LB1RF_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62978823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=295482299586 ops=62978807 p=12 *)
Lemma bsim_611_01 : halts (TM_from_str "1RB1LF_1LC1LG_1LE0LD_1LC1RG_1RF---_1LB1RF_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62978823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=189460720387 ops=63209060 p=12 *)
Lemma bsim_611_02 : halts (TM_from_str "1RB1LE_1RC1RA_0LD1RE_0LA1LD_1RF0RD_---1RG_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63209076). vm_cast_no_check (eq_refl (Some true)). Qed.
