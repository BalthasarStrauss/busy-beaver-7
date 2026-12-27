(* BSIM7_8798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191766994085419 ops=40542134 p=12 *)
Lemma bsim_8798_00 : halts (TM_from_str "1RB1LE_0RC1RB_1RD0RC_1LA0RG_0LF---_0LD0LG_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40542150). vm_cast_no_check (eq_refl (Some true)). Qed.
