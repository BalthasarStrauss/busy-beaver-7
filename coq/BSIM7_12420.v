(* BSIM7_12420.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12420) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42968655929757 ops=40496489 p=8 *)
Lemma bsim_12420_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RE1LD_0LC1RA_0LF0RA_1RG0RB_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
