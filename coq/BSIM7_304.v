(* BSIM7_304.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140715876710302 ops=49829195 p=7 *)
Lemma bsim_304_00 : halts (TM_from_str "1RB0LB_1LC1RF_0LG1LD_1RC1LE_1LF---_1LC0RF_0RA1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 49829211). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=165496727990295 ops=51132625 p=8 *)
Lemma bsim_304_01 : halts (TM_from_str "1RB1RD_0RC0RD_1LA---_0RE1LA_1LF0LB_0LG1LG_0LA0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 51132641). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153696728887152 ops=52385730 p=12 *)
Lemma bsim_304_02 : halts (TM_from_str "1RB0RA_0RC0RF_0LC1RD_1LE0RG_1RA0LF_1LE0LD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52385746). vm_cast_no_check (eq_refl (Some true)). Qed.
