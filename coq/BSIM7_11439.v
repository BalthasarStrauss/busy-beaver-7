(* BSIM7_11439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150695250358731 ops=47385080 p=12 *)
Lemma bsim_11439_00 : halts (TM_from_str "1RB0LF_1RC1LB_0LD1RE_1RA0LC_1LA0RC_0RA1LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47385096). vm_cast_no_check (eq_refl (Some true)). Qed.
