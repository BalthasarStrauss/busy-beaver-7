(* BSIM7_1811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1103399407701 ops=26450850 p=8 *)
Lemma bsim_1811_00 : halts (TM_from_str "1RB0RC_0LC1RG_1RE0LD_0LE0LC_1RF0RG_1LD1RD_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26450866). vm_cast_no_check (eq_refl (Some true)). Qed.
