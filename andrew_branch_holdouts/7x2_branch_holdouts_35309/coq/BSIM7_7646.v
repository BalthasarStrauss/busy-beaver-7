(* BSIM7_7646.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=243425597164 ops=451621528 p=12 *)
Lemma bsim_7646_00 : halts (TM_from_str "1RB0LG_1RC0LG_1LD1RF_0RF1LE_0LA1LC_0RB1RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451621544). vm_cast_no_check (eq_refl (Some true)). Qed.
