(* BSIM7_3439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71994720093907 ops=39184461 p=12 *)
Lemma bsim_3439_00 : halts (TM_from_str "1RB0RC_1RC1LD_1LB1RA_---1LE_0LC1LF_1LG0LG_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39184477). vm_cast_no_check (eq_refl (Some true)). Qed.
