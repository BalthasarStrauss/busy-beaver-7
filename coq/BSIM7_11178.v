(* BSIM7_11178.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=281580783660 ops=46543507 p=12 *)
Lemma bsim_11178_00 : halts (TM_from_str "1RB0RG_1LC0RD_0LD1LC_0RA1RE_1LC1RF_---1LG_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46543523). vm_cast_no_check (eq_refl (Some true)). Qed.
