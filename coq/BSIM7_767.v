(* BSIM7_767.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26937998178932 ops=39755807 p=12 *)
Lemma bsim_767_00 : halts (TM_from_str "1RB---_1RC0RB_0RD0RG_0RE0LG_1RF0LB_1RG0RA_1LD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39755823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66720156038674 ops=39891708 p=12 *)
Lemma bsim_767_01 : halts (TM_from_str "1RB0LD_0LC1LA_1LD1RC_1RE1LB_0LF0RE_0RD1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39891724). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=91713713594689 ops=39972171 p=12 *)
Lemma bsim_767_02 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1LA0LF_1RF1RD_1RA0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39972187). vm_cast_no_check (eq_refl (Some true)). Qed.
