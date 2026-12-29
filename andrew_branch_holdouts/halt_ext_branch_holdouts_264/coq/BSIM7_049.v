(* BSIM7_049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 49) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12781783258 ops=177377171 p=12 *)
Lemma bsim_049_00 : halts (TM_from_str "1RB---_1RC0LE_1LD0RC_1LG0RB_1LF1LA_1RD0LB_0LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 177377187). vm_cast_no_check (eq_refl (Some true)). Qed.
