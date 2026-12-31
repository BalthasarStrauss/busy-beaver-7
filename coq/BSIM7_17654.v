(* BSIM7_17654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33562868100417 ops=23289058 p=12 *)
Lemma bsim_17654_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1RB_1LE1LG_1LC1LF_0LA1LA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23289074). vm_cast_no_check (eq_refl (Some true)). Qed.
