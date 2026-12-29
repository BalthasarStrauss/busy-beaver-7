(* BSIM7_11904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163280398394059 ops=33906110 p=10 *)
Lemma bsim_11904_00 : halts (TM_from_str "1RB1RC_1LC1RA_1LD0RC_0LE1LE_0RF1LG_1RA---_1RB1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33906126). vm_cast_no_check (eq_refl (Some true)). Qed.
