(* BSIM7_9263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102165302546413 ops=41541846 p=12 *)
Lemma bsim_9263_00 : halts (TM_from_str "1RB0RG_0LC0RA_1LG1LD_1RE---_1RF1LE_0RB1RF_0LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41541862). vm_cast_no_check (eq_refl (Some true)). Qed.
