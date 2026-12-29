(* BSIM7_138.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18675824925 ops=472302 p=12 *)
Lemma bsim_138_00 : halts (TM_from_str "1RB1RG_1LC0RE_0LF0LD_1LA0LD_0RC1RF_1RA---_1RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 472318). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18677658373 ops=472313 p=12 *)
Lemma bsim_138_01 : halts (TM_from_str "1RB---_1RC1RG_1LD0RE_1LB0LD_0RF1RA_0LA0LD_1RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 472329). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18677658373 ops=472313 p=12 *)
Lemma bsim_138_02 : halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LA0LE_1LB0LE_0RD1RA_1RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 472329). vm_cast_no_check (eq_refl (Some true)). Qed.
