(* BSIM7_18432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66216645399 ops=22751675 p=6 *)
Lemma bsim_18432_00 : halts (TM_from_str "1RB0LC_1LC0RC_1RF1LD_0LE1LE_1RA1RB_---1RG_0RD0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22751691). vm_cast_no_check (eq_refl (Some true)). Qed.
