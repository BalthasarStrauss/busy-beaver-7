(* BSIM7_915.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215467269811 ops=1547616 p=12 *)
Lemma bsim_915_00 : halts (TM_from_str "1RB1LA_1LC0LD_1LD1RA_1LG1LE_1RF0LA_0RD0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547632). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=661150768255 ops=1551875 p=12 *)
Lemma bsim_915_01 : halts (TM_from_str "1RB0LG_1LC---_0LD1LC_1RE0RD_1RF0LA_1LE1LD_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1551891). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123121019633 ops=1552905 p=12 *)
Lemma bsim_915_02 : halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RE1RF_0RB0LB_0RD0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1552921). vm_cast_no_check (eq_refl (Some true)). Qed.
