(* BSIM7_3750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=202858785026 ops=31225752 p=4 *)
Lemma bsim_3750_00 : halts (TM_from_str "1RB1LB_1RC1RD_0LB---_1RE0RD_1RF0RG_1LG1LF_1RA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31225768). vm_cast_no_check (eq_refl (Some true)). Qed.
