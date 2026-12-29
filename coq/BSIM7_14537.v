(* BSIM7_14537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=473010070322 ops=24945675 p=8 *)
Lemma bsim_14537_00 : halts (TM_from_str "1RB0RD_1RC0RD_1LD1LC_1RE0LC_1RF0RA_1RG0RB_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24945691). vm_cast_no_check (eq_refl (Some true)). Qed.
