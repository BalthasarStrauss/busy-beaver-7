(* BSIM7_11813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106089598940054 ops=26211580 p=10 *)
Lemma bsim_11813_00 : halts (TM_from_str "1RB0RD_1RC1RF_1LD1LC_1RE0LC_0LG1RB_0RE0LA_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26211596). vm_cast_no_check (eq_refl (Some true)). Qed.
