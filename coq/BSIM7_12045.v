(* BSIM7_12045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79148552995015 ops=34196640 p=12 *)
Lemma bsim_12045_00 : halts (TM_from_str "1RB---_1LC1LB_0RD0LC_1LE1RF_0LB1LB_1RG0RC_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34196656). vm_cast_no_check (eq_refl (Some true)). Qed.
