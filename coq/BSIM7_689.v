(* BSIM7_689.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93333578624437 ops=27572713 p=12 *)
Lemma bsim_689_00 : halts (TM_from_str "1RB0LB_0LC1LB_1LD0LB_1LE0RF_1RD1LG_0RB0RD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27572729). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40124031087107 ops=27860921 p=12 *)
Lemma bsim_689_01 : halts (TM_from_str "1RB0LD_0LC0LA_1LA1RC_1RE0RB_1RF1RD_1RC1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27860937). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=602602917964 ops=28451542 p=8 *)
Lemma bsim_689_02 : halts (TM_from_str "1RB0LA_1LC1RD_1RB1LA_1RE1LD_1LA0RF_1RG0RB_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28451558). vm_cast_no_check (eq_refl (Some true)). Qed.
