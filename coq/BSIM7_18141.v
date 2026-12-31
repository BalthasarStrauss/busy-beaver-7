(* BSIM7_18141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44108077815 ops=21495556 p=12 *)
Lemma bsim_18141_00 : halts (TM_from_str "1RB0RC_0LC0RF_1LF0RD_1LE1LB_1RA0LG_0LE0RD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21495572). vm_cast_no_check (eq_refl (Some true)). Qed.
