(* BSIM7_9134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52825175876148 ops=28904293 p=10 *)
Lemma bsim_9134_00 : halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_1RG1RA_1LD1RF_0RD1RD_---1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28904309). vm_cast_no_check (eq_refl (Some true)). Qed.
