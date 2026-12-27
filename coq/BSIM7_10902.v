(* BSIM7_10902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163618467141789 ops=45937323 p=10 *)
Lemma bsim_10902_00 : halts (TM_from_str "1RB0LG_1RC0LC_1LD1RF_0RD1LE_1LF0LA_1LB0RF_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45937339). vm_cast_no_check (eq_refl (Some true)). Qed.
