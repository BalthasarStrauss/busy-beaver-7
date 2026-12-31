(* BSIM7_18503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622702217854 ops=22767821 p=12 *)
Lemma bsim_18503_00 : halts (TM_from_str "1RB---_0LB0RC_1LD1RB_1LE1LG_1LF0RB_1LA0LC_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22767837). vm_cast_no_check (eq_refl (Some true)). Qed.
