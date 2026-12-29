(* BSIM7_15255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34733836102 ops=26310037 p=12 *)
Lemma bsim_15255_00 : halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0RE0LF_0RC1LF_1LG0LE_1LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26310053). vm_cast_no_check (eq_refl (Some true)). Qed.
