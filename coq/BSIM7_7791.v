(* BSIM7_7791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2963900689080 ops=30649772 p=11 *)
Lemma bsim_7791_00 : halts (TM_from_str "1RB0RG_1RC1LE_1RD0LC_1LE1RF_1RF0LE_0RA1RB_1RA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 30649788). vm_cast_no_check (eq_refl (Some true)). Qed.
