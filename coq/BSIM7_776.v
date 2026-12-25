(* BSIM7_776.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753204044184 ops=41322485 p=12 *)
Lemma bsim_776_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1RG1RE_0RC1RF_1RA0RC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322501). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42753220060208 ops=41322489 p=12 *)
Lemma bsim_776_01 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_0RG1RE_1LE1RF_1RA0RC_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322505). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163484387260 ops=41411843 p=12 *)
Lemma bsim_776_02 : halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LC0LD_0RF0LA_1RA1LC_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411859). vm_cast_no_check (eq_refl (Some true)). Qed.
