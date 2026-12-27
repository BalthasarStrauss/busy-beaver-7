(* BSIM7_4854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=313501602168000 ops=32212201 p=12 *)
Lemma bsim_4854_00 : halts (TM_from_str "1RB---_0RC1LD_1LA0RB_0LF1LE_1LD0LF_1RB1LG_1LC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32212217). vm_cast_no_check (eq_refl (Some true)). Qed.
