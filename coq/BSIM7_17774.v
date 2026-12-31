(* BSIM7_17774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301633560937 ops=24883587 p=12 *)
Lemma bsim_17774_00 : halts (TM_from_str "1RB0RG_1LC1RE_1RD0LB_0RA1LE_0LC0RF_---1RC_1RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
