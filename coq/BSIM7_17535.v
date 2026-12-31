(* BSIM7_17535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39222779032 ops=20870266 p=12 *)
Lemma bsim_17535_00 : halts (TM_from_str "1RB1RE_0LC1RE_1LD1LB_0RA1LC_1RF0RG_---0RA_1RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20870282). vm_cast_no_check (eq_refl (Some true)). Qed.
