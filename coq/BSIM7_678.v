(* BSIM7_678.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3570792482821 ops=22862998 p=12 *)
Lemma bsim_678_00 : halts (TM_from_str "1RB1LE_0RC1RB_0LD0RB_1RE---_0LF0LB_0LG1LF_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22863014). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16126079306827 ops=22878642 p=9 *)
Lemma bsim_678_01 : halts (TM_from_str "1RB0LE_0RC1RA_1LC0RD_1RB0LE_1LF1LG_0LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49158953193351 ops=22967150 p=12 *)
Lemma bsim_678_02 : halts (TM_from_str "1RB0RC_1LC0LA_1RE1LD_0LB1LD_0RA0RF_1RG0LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22967166). vm_cast_no_check (eq_refl (Some true)). Qed.
