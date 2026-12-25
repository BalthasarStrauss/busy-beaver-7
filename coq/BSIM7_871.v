(* BSIM7_871.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14803857514909 ops=24846775 p=9 *)
Lemma bsim_871_00 : halts (TM_from_str "1RB1RG_1RC0LE_1RD1RF_1LB0RB_0LB0LD_1RG---_1RA1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24846791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28333282237601 ops=25005990 p=12 *)
Lemma bsim_871_01 : halts (TM_from_str "1RB0LE_1RC1RF_1RD---_1RE0RA_1LA1LE_1RG0RA_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25006006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301610633000 ops=25172760 p=12 *)
Lemma bsim_871_02 : halts (TM_from_str "1RB1LD_1LC0RA_0LF1RD_0RB0LE_---1LB_1LA0LG_1LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
