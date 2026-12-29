(* BSIM7_2181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15799847872 ops=9946247 p=12 *)
Lemma bsim_2181_00 : halts (TM_from_str "1RB0RC_1LC1LD_1RA0LB_0RE1LC_1RC1RF_1RG0LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9946263). vm_cast_no_check (eq_refl (Some true)). Qed.
