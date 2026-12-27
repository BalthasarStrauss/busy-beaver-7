(* BSIM7_10400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54998709072876 ops=44385900 p=12 *)
Lemma bsim_10400_00 : halts (TM_from_str "1RB1LE_1LC0RF_1RA0LD_0LC0LB_1RB0RA_1RG0RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44385916). vm_cast_no_check (eq_refl (Some true)). Qed.
