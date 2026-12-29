(* BSIM7_1608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=666636611163 ops=3521083 p=12 *)
Lemma bsim_1608_00 : halts (TM_from_str "1RB---_1LC1LB_0RD0LB_1RF0LE_1RE0RC_0RG1RD_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3521099). vm_cast_no_check (eq_refl (Some true)). Qed.
