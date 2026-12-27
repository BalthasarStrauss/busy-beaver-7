(* BSIM7_10198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87060292529 ops=43182858 p=12 *)
Lemma bsim_10198_00 : halts (TM_from_str "1RB0RC_1LB1RC_1RA1LD_1RE0LD_0LC0RF_0RG---_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43182874). vm_cast_no_check (eq_refl (Some true)). Qed.
