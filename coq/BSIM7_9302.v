(* BSIM7_9302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100918269527488 ops=41727430 p=12 *)
Lemma bsim_9302_00 : halts (TM_from_str "1RB---_1LC0LC_1RD1LB_0RC0LE_1RF1RE_1RA1RG_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41727446). vm_cast_no_check (eq_refl (Some true)). Qed.
