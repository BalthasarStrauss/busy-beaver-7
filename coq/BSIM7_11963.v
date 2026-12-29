(* BSIM7_11963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22430444295206 ops=24488397 p=12 *)
Lemma bsim_11963_00 : halts (TM_from_str "1RB0RB_0RC1RA_1LD1LG_1LE---_0LF1LF_0RG0LE_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24488413). vm_cast_no_check (eq_refl (Some true)). Qed.
