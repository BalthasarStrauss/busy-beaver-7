(* BSIM7_11724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5607307093631 ops=23741924 p=12 *)
Lemma bsim_11724_00 : halts (TM_from_str "1RB0RD_0LC0LD_1RC1LB_1RE1LC_1RF1RA_1RG1RD_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23741940). vm_cast_no_check (eq_refl (Some true)). Qed.
