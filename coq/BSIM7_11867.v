(* BSIM7_11867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84173561198 ops=31001904 p=12 *)
Lemma bsim_11867_00 : halts (TM_from_str "1RB1RC_0LC1RA_0RA1LD_1LE0LG_1RF1LB_---1RA_0LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31001920). vm_cast_no_check (eq_refl (Some true)). Qed.
