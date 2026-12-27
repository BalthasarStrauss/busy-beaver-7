(* BSIM7_9593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23994260020218 ops=22831131 p=12 *)
Lemma bsim_9593_00 : halts (TM_from_str "1RB0RE_1LC1LB_0RD0LB_1RA1RD_0RF1RC_1RG1RC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22831147). vm_cast_no_check (eq_refl (Some true)). Qed.
