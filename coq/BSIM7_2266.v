(* BSIM7_2266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672578464932 ops=31709378 p=7 *)
Lemma bsim_2266_00 : halts (TM_from_str "1RB1LC_1RC0RD_0LB1RD_1RE0LD_1LA0RF_0RC1RG_1RE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31709394). vm_cast_no_check (eq_refl (Some true)). Qed.
