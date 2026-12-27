(* BSIM7_5667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165663037901638 ops=35871176 p=12 *)
Lemma bsim_5667_00 : halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0RA_---1RF_1RB0RG_0RF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35871192). vm_cast_no_check (eq_refl (Some true)). Qed.
