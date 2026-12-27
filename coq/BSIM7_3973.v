(* BSIM7_3973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4916632319096 ops=30097539 p=8 *)
Lemma bsim_3973_00 : halts (TM_from_str "1RB0LG_0LC0RB_0RD1RD_1RE0RA_1LF1LC_0LA0LE_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30097555). vm_cast_no_check (eq_refl (Some true)). Qed.
