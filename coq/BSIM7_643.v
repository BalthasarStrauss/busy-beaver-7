(* BSIM7_643.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19535191073925 ops=24476527 p=12 *)
Lemma bsim_643_00 : halts (TM_from_str "1RB---_1LB1RC_0RG0RD_0RE1RF_1LE1RC_1RA1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22430444295110 ops=24488397 p=12 *)
Lemma bsim_643_01 : halts (TM_from_str "1RB0RB_0RC1RA_1LD0RB_1LE---_0LF1LF_0RG0LE_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24488413). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16513534484064 ops=24609649 p=8 *)
Lemma bsim_643_02 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LA0LE_1RB1LF_1LG0LC_---0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24609665). vm_cast_no_check (eq_refl (Some true)). Qed.
