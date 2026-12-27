(* BSIM7_9112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891160318563 ops=26050603 p=12 *)
Lemma bsim_9112_00 : halts (TM_from_str "1RB---_1LC0RC_0RF0RD_0LE1RD_1LG1LF_0LG1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26050619). vm_cast_no_check (eq_refl (Some true)). Qed.
