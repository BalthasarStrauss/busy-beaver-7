(* BSIM7_14676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34359766596 ops=21705070 p=12 *)
Lemma bsim_14676_00 : halts (TM_from_str "1RB0RB_1LC1RA_0LG1LD_0LE1LG_1RE0LF_---1LB_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21705086). vm_cast_no_check (eq_refl (Some true)). Qed.
