(* BSIM7_4137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10157380121351 ops=35404134 p=12 *)
Lemma bsim_4137_00 : halts (TM_from_str "1RB0RF_0RC1LC_0LD0LB_1LE1LB_1RF0LC_1RA0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35404150). vm_cast_no_check (eq_refl (Some true)). Qed.
