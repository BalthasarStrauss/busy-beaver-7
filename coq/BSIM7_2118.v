(* BSIM7_2118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24550757342913 ops=30016500 p=12 *)
Lemma bsim_2118_00 : halts (TM_from_str "1RB1RF_1RC1RG_1LD0LC_0RE1LC_1LF1RE_1LA0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30016516). vm_cast_no_check (eq_refl (Some true)). Qed.
