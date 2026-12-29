(* BSIM7_11865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149764960467146 ops=30987020 p=10 *)
Lemma bsim_11865_00 : halts (TM_from_str "1RB1LF_1LC0RA_1LE0LD_0LB0RE_1RF0LG_0RB1RD_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30987036). vm_cast_no_check (eq_refl (Some true)). Qed.
