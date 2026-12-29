(* BSIM7_4660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97244956816 ops=54367235 p=12 *)
Lemma bsim_4660_00 : halts (TM_from_str "1RB1RA_1RC1LB_1LD0RA_---1LE_1LC0LF_1RG0LG_1LB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54367251). vm_cast_no_check (eq_refl (Some true)). Qed.
