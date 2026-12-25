(* BSIM7_408.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632995 ops=24826835 p=12 *)
Lemma bsim_408_00 : halts (TM_from_str "1RB1LC_1RC0LF_0RD0LD_1RE0RA_1LB1RG_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12169241507934 ops=24883587 p=12 *)
Lemma bsim_408_01 : halts (TM_from_str "1RB0RE_1LC1RG_1RD0LB_0RA1LE_1RC1RF_0LA0LE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125552222877 ops=48019096 p=12 *)
Lemma bsim_408_02 : halts (TM_from_str "1RB1LD_1LC0LC_1LA1RA_0LG1LE_1LC1RF_0LG0RE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019112). vm_cast_no_check (eq_refl (Some true)). Qed.
