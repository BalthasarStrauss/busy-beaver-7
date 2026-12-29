(* BSIM7_13209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37401717578 ops=32437385 p=12 *)
Lemma bsim_13209_00 : halts (TM_from_str "1RB1RG_1RC1LB_1LB0RD_1LE1RD_0LE1LF_1RA0LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437401). vm_cast_no_check (eq_refl (Some true)). Qed.
