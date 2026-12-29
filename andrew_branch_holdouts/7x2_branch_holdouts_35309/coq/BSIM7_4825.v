(* BSIM7_4825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92604468211 ops=38572307 p=12 *)
Lemma bsim_4825_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1LA0LC_0LD1LF_0RG1RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38572323). vm_cast_no_check (eq_refl (Some true)). Qed.
