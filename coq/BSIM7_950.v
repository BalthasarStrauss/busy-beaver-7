(* BSIM7_950.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34118147499697 ops=20736212 p=12 *)
Lemma bsim_950_00 : halts (TM_from_str "1RB0RA_1LC0RA_0RF1LD_0LE0LG_1RC0LA_---0LG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20736228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8718320267402 ops=20874143 p=12 *)
Lemma bsim_950_01 : halts (TM_from_str "1RB1LF_1LC1LA_1RE0RD_1LC1RE_0LA0RC_1LB0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20874159). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=181757836412 ops=20942614 p=10 *)
Lemma bsim_950_02 : halts (TM_from_str "1RB0LE_0LC1RA_1RB1LD_0RD1LC_0LF1LA_1RD0LG_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20942630). vm_cast_no_check (eq_refl (Some true)). Qed.
