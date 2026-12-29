(* BSIM7_11873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65613843757 ops=31295135 p=12 *)
Lemma bsim_11873_00 : halts (TM_from_str "1RB0LB_1LC1RD_1RE1RD_0RC1LA_1LF1RC_---1LG_1LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31295151). vm_cast_no_check (eq_refl (Some true)). Qed.
