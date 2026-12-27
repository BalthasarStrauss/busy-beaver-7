(* BSIM7_6872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241485261854 ops=30000928 p=8 *)
Lemma bsim_6872_00 : halts (TM_from_str "1RB0RB_1RC1RG_0LC0RD_1RE0LE_1LD1LF_0LD1RA_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30000944). vm_cast_no_check (eq_refl (Some true)). Qed.
