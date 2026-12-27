(* BSIM7_3758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155522806848788 ops=33067335 p=12 *)
Lemma bsim_3758_00 : halts (TM_from_str "1RB0RG_1LC0LC_1RE0LD_0LB1LE_1RA1LF_0RC1RC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33067351). vm_cast_no_check (eq_refl (Some true)). Qed.
