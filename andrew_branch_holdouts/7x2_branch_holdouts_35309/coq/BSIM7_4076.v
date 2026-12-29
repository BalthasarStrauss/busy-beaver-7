(* BSIM7_4076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22653188031574 ops=43083567 p=9 *)
Lemma bsim_4076_00 : halts (TM_from_str "1RB0RF_1LC0RG_0LE1LD_1LC0LB_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 43083583). vm_cast_no_check (eq_refl (Some true)). Qed.
