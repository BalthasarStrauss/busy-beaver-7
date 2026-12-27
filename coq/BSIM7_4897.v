(* BSIM7_4897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36847471228746 ops=24135463 p=8 *)
Lemma bsim_4897_00 : halts (TM_from_str "1RB---_1RC0RB_0RD1RB_1RE1LB_1RF0RA_1LG0LF_0LC0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24135479). vm_cast_no_check (eq_refl (Some true)). Qed.
