(* BSIM7_15300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63662323569 ops=21261316 p=8 *)
Lemma bsim_15300_00 : halts (TM_from_str "1RB0LC_0LA1LF_0RD0LG_1LE1RF_0RD0LB_1RD1RC_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21261332). vm_cast_no_check (eq_refl (Some true)). Qed.
