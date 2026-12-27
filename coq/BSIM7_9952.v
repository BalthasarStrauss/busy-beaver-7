(* BSIM7_9952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=128981530002 ops=43499570 p=6 *)
Lemma bsim_9952_00 : ~ halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LB_1RE0RF_0LA0RG_0LD---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 43499586). vm_cast_no_check (eq_refl (Some false)). Qed.
