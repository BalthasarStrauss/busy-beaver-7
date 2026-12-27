(* BSIM7_6582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538638247706 ops=33065193 p=12 *)
Lemma bsim_6582_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD0RA_1LE1LD_0LA0LC_1RF0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
