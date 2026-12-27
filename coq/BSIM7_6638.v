(* BSIM7_6638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146245303167705 ops=38114564 p=12 *)
Lemma bsim_6638_00 : halts (TM_from_str "1RB1LF_0LC0RB_0RD0LB_1RE0LG_1LA1LG_1LC---_1LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38114580). vm_cast_no_check (eq_refl (Some true)). Qed.
