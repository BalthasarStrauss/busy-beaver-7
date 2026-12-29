(* BSIM7_7884.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7884) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13626748190 ops=676456150 p=6 *)
Lemma bsim_7884_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RE0RD_1RF0RB_1RA1RG_0RA0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 676456166). vm_cast_no_check (eq_refl (Some true)). Qed.
