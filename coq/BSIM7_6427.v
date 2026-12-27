(* BSIM7_6427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34482076993631 ops=25594250 p=12 *)
Lemma bsim_6427_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RD1RC_1RE---_1LF1LE_0RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25594266). vm_cast_no_check (eq_refl (Some true)). Qed.
