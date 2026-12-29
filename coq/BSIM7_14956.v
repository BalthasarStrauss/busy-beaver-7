(* BSIM7_14956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737438026348 ops=22648173 p=12 *)
Lemma bsim_14956_00 : halts (TM_from_str "1RB0RC_1LC1LF_1RA0RD_0LE1LD_0LB1LG_0LC0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22648189). vm_cast_no_check (eq_refl (Some true)). Qed.
