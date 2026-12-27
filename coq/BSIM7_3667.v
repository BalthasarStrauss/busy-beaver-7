(* BSIM7_3667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13973849378177 ops=22562213 p=12 *)
Lemma bsim_3667_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LA0LE_1LF1RC_0LC0LB_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22562229). vm_cast_no_check (eq_refl (Some true)). Qed.
