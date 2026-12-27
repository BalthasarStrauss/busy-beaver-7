(* BSIM7_7021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67540290838 ops=32191296 p=6 *)
Lemma bsim_7021_00 : halts (TM_from_str "1RB1LF_0LC0RA_1LE1RD_1RC1RF_0RD0LF_0RB1RG_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32191312). vm_cast_no_check (eq_refl (Some true)). Qed.
