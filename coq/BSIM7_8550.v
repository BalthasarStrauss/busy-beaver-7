(* BSIM7_8550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33562875794427 ops=23289058 p=12 *)
Lemma bsim_8550_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD0RF_1LE1LG_1LC1LF_0LA1LA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23289074). vm_cast_no_check (eq_refl (Some true)). Qed.
