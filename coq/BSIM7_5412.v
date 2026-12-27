(* BSIM7_5412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64813029317730 ops=28316454 p=10 *)
Lemma bsim_5412_00 : halts (TM_from_str "1RB0RA_1LC1LF_0LE1LD_0LC0LB_0LF0RA_0RG1RA_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28316470). vm_cast_no_check (eq_refl (Some true)). Qed.
