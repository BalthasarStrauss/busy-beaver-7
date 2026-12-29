(* BSIM7_569.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12277137256 ops=1178488 p=12 *)
Lemma bsim_569_00 : halts (TM_from_str "1RB0LF_1LC0RA_0LE0LD_1LC1LB_0LF1LA_1RG1LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1178504). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12277137256 ops=1178488 p=12 *)
Lemma bsim_569_01 : halts (TM_from_str "1RB0LF_1LC0RA_0LE0LD_1LC1LB_0LF1LA_1RG1RF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1178504). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12277137256 ops=1178488 p=12 *)
Lemma bsim_569_02 : halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_1LC1LB_1LF1LA_1RG0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1178504). vm_cast_no_check (eq_refl (Some true)). Qed.
