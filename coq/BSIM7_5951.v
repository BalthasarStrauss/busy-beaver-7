(* BSIM7_5951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65156375874806 ops=25631415 p=12 *)
Lemma bsim_5951_00 : halts (TM_from_str "1RB0LB_1RC0RG_1LD---_0RE0LD_1LC0LF_1RA0LG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25631431). vm_cast_no_check (eq_refl (Some true)). Qed.
