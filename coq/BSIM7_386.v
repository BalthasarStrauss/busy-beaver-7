(* BSIM7_386.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203957446990 ops=74710906 p=12 *)
Lemma bsim_386_00 : halts (TM_from_str "1RB1LC_0LA1RD_1LA0RG_---1LE_0LD1LF_0RA1RF_1LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74710922). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=308267955338 ops=75206559 p=12 *)
Lemma bsim_386_01 : halts (TM_from_str "1RB1RG_0RC---_1LD1LG_0RE1LF_0LC1RD_0LF1LE_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75206575). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=370933157078 ops=75801042 p=12 *)
Lemma bsim_386_02 : halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RE1RD_0RF1RC_1LF0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75801058). vm_cast_no_check (eq_refl (Some true)). Qed.
