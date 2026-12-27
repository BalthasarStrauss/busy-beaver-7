(* BSIM7_4791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81103065678032 ops=25232572 p=12 *)
Lemma bsim_4791_00 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE0RA_1RF0RB_0RC1RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25232588). vm_cast_no_check (eq_refl (Some true)). Qed.
