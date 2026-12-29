(* BSIM7_15018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117556111135004 ops=20342654 p=12 *)
Lemma bsim_15018_00 : halts (TM_from_str "1RB0RC_1RC0LE_1LD0RA_0LB1RA_0LC1LF_0RB1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20342670). vm_cast_no_check (eq_refl (Some true)). Qed.
