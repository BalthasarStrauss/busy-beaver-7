(* BSIM7_653.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19936120075041 ops=28081810 p=12 *)
Lemma bsim_653_00 : halts (TM_from_str "1RB1RA_0RC1RF_1RD0RD_1LE0LD_0RA1LD_---0RG_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28081826). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125484065592456 ops=28122017 p=12 *)
Lemma bsim_653_01 : halts (TM_from_str "1RB1LF_1RC1RG_1RD0LE_1RE0RD_1LA1LE_0LA0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28122033). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18336161913 ops=28213668 p=4 *)
Lemma bsim_653_02 : halts (TM_from_str "1RB0LD_0LC1RA_1RD1LC_0RE1LB_0RG1RF_0RC---_1RB1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 28213684). vm_cast_no_check (eq_refl (Some true)). Qed.
