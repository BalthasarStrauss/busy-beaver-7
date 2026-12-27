(* BSIM7_4733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63826195538142 ops=34789061 p=12 *)
Lemma bsim_4733_00 : halts (TM_from_str "1RB0RE_0LC0RB_0RA1LD_1LC---_1LF1LE_0LG0LB_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34789077). vm_cast_no_check (eq_refl (Some true)). Qed.
