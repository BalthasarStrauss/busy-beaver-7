(* BSIM7_145.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=273978781607531 ops=63631875 p=12 *)
Lemma bsim_145_00 : halts (TM_from_str "1RB1LF_1LC0RG_1LA1RD_1LE0RD_1RF0RA_0LC0LB_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63631891). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=220757532919 ops=83461038 p=12 *)
Lemma bsim_145_01 : halts (TM_from_str "1RB0LE_1LC1RB_1LG0LD_1RE1LD_1LF0RB_0RD1LA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83461054). vm_cast_no_check (eq_refl (Some true)). Qed.
