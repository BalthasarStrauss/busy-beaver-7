(* BSIM7_2197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148625801641 ops=10590921 p=4 *)
Lemma bsim_2197_00 : halts (TM_from_str "1RB0RE_0RC0LB_1LD1RE_1LB---_1RF1RA_1LF0RG_1RC0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 10590937). vm_cast_no_check (eq_refl (Some true)). Qed.
