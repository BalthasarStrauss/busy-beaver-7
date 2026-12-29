(* BSIM7_5082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190878424056914 ops=71540969 p=12 *)
Lemma bsim_5082_00 : halts (TM_from_str "1RB---_0RC1RA_1RD1RB_0RE0LE_1LF1RC_0LG0LF_1LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71540985). vm_cast_no_check (eq_refl (Some true)). Qed.
