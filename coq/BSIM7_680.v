(* BSIM7_680.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65153581258959 ops=23425973 p=12 *)
Lemma bsim_680_00 : halts (TM_from_str "1RB0LC_1LA1RB_0LB1RD_0RE1LG_1LF0RD_0LD---_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23425989). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40896013742882 ops=23447447 p=12 *)
Lemma bsim_680_01 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_1LA0LE_1LF1RG_0LD1LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23447463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42599334381 ops=23478881 p=12 *)
Lemma bsim_680_02 : halts (TM_from_str "1RB1RF_1RC0RA_1LD1RG_1LE1LD_1RA1LG_---1RC_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23478897). vm_cast_no_check (eq_refl (Some true)). Qed.
