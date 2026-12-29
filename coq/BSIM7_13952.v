(* BSIM7_13952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52967470653 ops=23210771 p=12 *)
Lemma bsim_13952_00 : halts (TM_from_str "1RB1RE_1RC1RF_0LD1RA_---1LC_0RB1RA_1LG0LA_1LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23210787). vm_cast_no_check (eq_refl (Some true)). Qed.
