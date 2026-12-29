(* BSIM7_6372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26126029288 ops=115857582 p=2 *)
Lemma bsim_6372_00 : halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RA0RF_1RG---_0LG1LB") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 115857598). vm_cast_no_check (eq_refl (Some true)). Qed.
