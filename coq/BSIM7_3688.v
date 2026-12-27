(* BSIM7_3688.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3688) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=15915982600212 ops=25022395 p=10 *)
Lemma bsim_3688_00 : ~ halts (TM_from_str "1RB1RG_1LC0RD_1LD0LB_0LE0LD_0RF1RC_1RE1RA_1LC---") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 25022411). vm_cast_no_check (eq_refl (Some false)). Qed.
