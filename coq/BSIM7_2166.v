(* BSIM7_2166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74583166116578 ops=30682374 p=12 *)
Lemma bsim_2166_00 : halts (TM_from_str "1RB1LC_1LC1LD_1RD0LC_0RE1RF_0LB1RA_---0RG_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
