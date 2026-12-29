(* BSIM7_276.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12386348500 ops=541249 p=12 *)
Lemma bsim_276_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC1RE_0LF0LG_1LA0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 541265). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12386348499 ops=541249 p=12 *)
Lemma bsim_276_01 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC1RG_0LF0LG_1LA0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 541265). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11994277004 ops=542125 p=12 *)
Lemma bsim_276_02 : halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1RA1LB_0LF0RC_---1LG_0LG1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 542141). vm_cast_no_check (eq_refl (Some true)). Qed.
