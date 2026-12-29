(* BSIM7_14156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46800910145592 ops=23926443 p=12 *)
Lemma bsim_14156_00 : halts (TM_from_str "1RB1RC_1LC0RB_1LD1RB_0RC0LE_1LF0LG_0LA0RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926459). vm_cast_no_check (eq_refl (Some true)). Qed.
