(* BSIM7_012.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34715857034900 ops=24265677 p=9 *)
Lemma bsim_012_00 : halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LB0LB_0RG1RF_0RB---_0RC0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24265693). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50859805705 ops=24432168 p=12 *)
Lemma bsim_012_01 : halts (TM_from_str "1RB1RD_1LC1LG_0RA0LB_1LE0LF_0RF1LD_0RA1RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24432184). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=60076601376653 ops=24476018 p=12 *)
Lemma bsim_012_02 : halts (TM_from_str "1RB0LA_1RC0RE_1LD1LB_1RC1LA_---1RF_0RG1RG_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476034). vm_cast_no_check (eq_refl (Some true)). Qed.
