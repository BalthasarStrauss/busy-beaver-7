(* BSIM7_7876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12553044605 ops=632199703 p=6 *)
Lemma bsim_7876_00 : halts (TM_from_str "1RB0RD_1RC1RG_1RD0LC_1LE1RF_---1LC_1RA0RF_1LB0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 632199719). vm_cast_no_check (eq_refl (Some true)). Qed.
