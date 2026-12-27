(* BSIM7_3157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70544940136 ops=37841524 p=10 *)
Lemma bsim_3157_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD1LB_0RG0LE_0LC1RF_0RA0LD_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37841540). vm_cast_no_check (eq_refl (Some true)). Qed.
