(* BSIM7_462.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=662706171127 ops=22313495 p=12 *)
Lemma bsim_462_00 : halts (TM_from_str "1RB1RF_1LC0RA_0LE1LD_1LE0LG_1LF0RD_1RB0LB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22313511). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17383661093668 ops=24053595 p=12 *)
Lemma bsim_462_01 : halts (TM_from_str "1RB0RC_1RC---_1LD0LC_1RE1LC_1LF0RF_1RG1LD_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24053611). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=241150652250204 ops=26345002 p=10 *)
Lemma bsim_462_02 : halts (TM_from_str "1RB0LB_1LC1RE_1LE0LD_0LE1LA_1RF0RE_0RG1LD_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26345018). vm_cast_no_check (eq_refl (Some true)). Qed.
