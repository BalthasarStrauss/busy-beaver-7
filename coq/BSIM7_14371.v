(* BSIM7_14371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71550802650994 ops=24888305 p=7 *)
Lemma bsim_14371_00 : halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1RA0LE_1LF1LE_1RF1LG_---0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24888321). vm_cast_no_check (eq_refl (Some true)). Qed.
