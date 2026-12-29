(* BSIM7_14830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2530053287165 ops=26084260 p=8 *)
Lemma bsim_14830_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_0LC1LA_1RF1RB_0RB0RG_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26084276). vm_cast_no_check (eq_refl (Some true)). Qed.
