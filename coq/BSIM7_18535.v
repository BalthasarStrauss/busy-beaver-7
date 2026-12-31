(* BSIM7_18535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30343617983478 ops=22286255 p=10 *)
Lemma bsim_18535_00 : halts (TM_from_str "1RB0LE_1RC1LC_1LD1RF_0RE0LD_0LC1LB_0RG0RA_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22286271). vm_cast_no_check (eq_refl (Some true)). Qed.
