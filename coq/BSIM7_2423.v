(* BSIM7_2423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185542836228061 ops=33550410 p=12 *)
Lemma bsim_2423_00 : halts (TM_from_str "1RB0LE_1RC1RG_1LD1RC_---1LA_1LF1RG_1RB0LC_1LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33550426). vm_cast_no_check (eq_refl (Some true)). Qed.
