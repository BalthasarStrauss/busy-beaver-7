(* BSIM7_083.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 83) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11190931972 ops=379905 p=12 *)
Lemma bsim_083_00 : halts (TM_from_str "1RB1LB_1LC0RD_1RF0LD_0LE1RF_1RA0LG_0RE---_0RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 379921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23176561579 ops=381796 p=12 *)
Lemma bsim_083_01 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0LG_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 381812). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23087256204 ops=385725 p=12 *)
Lemma bsim_083_02 : halts (TM_from_str "1RB0RB_1RC---_1LD1LC_1RE0LC_1RA0LF_1RD1RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385741). vm_cast_no_check (eq_refl (Some true)). Qed.
