(* BSIM7_12759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464799668519 ops=39077678 p=12 *)
Lemma bsim_12759_00 : halts (TM_from_str "1RB1RE_1LC0LB_1LD0LB_0RA1RF_1RD0RF_1RE1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39077694). vm_cast_no_check (eq_refl (Some true)). Qed.
