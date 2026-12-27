(* BSIM7_6001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=77020952756 ops=33285871 p=6 *)
Lemma bsim_6001_00 : ~ halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RE1RF_1LC0RG_0LE---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 33285887). vm_cast_no_check (eq_refl (Some false)). Qed.
