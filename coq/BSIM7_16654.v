(* BSIM7_16654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=170296543495 ops=22681484 p=12 *)
Lemma bsim_16654_00 : halts (TM_from_str "1RB0RG_1LC0RA_1RF1LD_0LE---_0RB1LF_0LB0RC_1LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22681500). vm_cast_no_check (eq_refl (Some true)). Qed.
