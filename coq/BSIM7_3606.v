(* BSIM7_3606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3831360983368 ops=39451462 p=12 *)
Lemma bsim_3606_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0LC0LD_1RF1LB_0RG---_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39451478). vm_cast_no_check (eq_refl (Some true)). Qed.
