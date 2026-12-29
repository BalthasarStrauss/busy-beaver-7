(* BSIM7_6873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19766830228 ops=224574855 p=12 *)
Lemma bsim_6873_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RF0LD_1RE0LB_0RC0RG_1RB1RD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 224574871). vm_cast_no_check (eq_refl (Some true)). Qed.
