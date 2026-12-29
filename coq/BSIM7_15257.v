(* BSIM7_15257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=218671970914 ops=26316007 p=6 *)
Lemma bsim_15257_00 : halts (TM_from_str "1RB0RC_0LC1RA_0RF1RD_1LE0RG_1LC0LE_1LG1LB_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26316023). vm_cast_no_check (eq_refl (Some true)). Qed.
