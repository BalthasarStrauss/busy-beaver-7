(* BSIM7_12984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6266165745772 ops=24110111 p=6 *)
Lemma bsim_12984_00 : halts (TM_from_str "1RB0LB_1LC0LB_1RE0RD_0LB1LD_1RF0RC_0RA0RG_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24110127). vm_cast_no_check (eq_refl (Some true)). Qed.
