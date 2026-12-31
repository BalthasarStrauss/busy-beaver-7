(* BSIM7_15963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176980617 ops=21075677 p=12 *)
Lemma bsim_15963_00 : halts (TM_from_str "1RB0RC_0LC---_1LD1RC_0LF1LE_0LC0LG_1RF0RC_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.
