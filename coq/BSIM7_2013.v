(* BSIM7_2013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59870147566746 ops=28980158 p=12 *)
Lemma bsim_2013_00 : halts (TM_from_str "1RB0RF_1RC0RG_1LD0LE_1RF1LC_1RC0LB_---0RB_0LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28980174). vm_cast_no_check (eq_refl (Some true)). Qed.
