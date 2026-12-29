(* BSIM7_15157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891117803979 ops=25216847 p=12 *)
Lemma bsim_15157_00 : halts (TM_from_str "1RB---_1LB0RC_0RF1RD_0LE0LE_1LG1LF_0LG1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
