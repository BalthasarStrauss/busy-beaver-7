(* BSIM7_16438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20874306264772 ops=21877008 p=12 *)
Lemma bsim_16438_00 : halts (TM_from_str "1RB0LB_1LC1RF_0LE1LD_0LC0LD_1RF0RG_0RA1RE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21877024). vm_cast_no_check (eq_refl (Some true)). Qed.
