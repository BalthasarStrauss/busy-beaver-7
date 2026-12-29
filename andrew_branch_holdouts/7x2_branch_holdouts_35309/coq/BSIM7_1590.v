(* BSIM7_1590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=639393187256 ops=3206251 p=8 *)
Lemma bsim_1590_00 : halts (TM_from_str "1RB0RG_1LC1LB_1RD0LC_1LE0RF_1RF1LC_1RA0RB_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 3206267). vm_cast_no_check (eq_refl (Some true)). Qed.
