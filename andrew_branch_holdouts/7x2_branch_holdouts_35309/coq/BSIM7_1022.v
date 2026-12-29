(* BSIM7_1022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148643203851 ops=2092311 p=12 *)
Lemma bsim_1022_00 : halts (TM_from_str "1RB---_1LC1RG_1LE1LD_1LC1RA_1LF0RF_1RG0LC_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2092327). vm_cast_no_check (eq_refl (Some true)). Qed.
