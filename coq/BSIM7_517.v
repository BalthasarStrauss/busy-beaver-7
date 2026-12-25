(* BSIM7_517.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54130639490 ops=26147761 p=12 *)
Lemma bsim_517_00 : halts (TM_from_str "1RB1RA_1LC1LG_0LE1RD_1LF0RB_---0LD_1RA1LD_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54137112391 ops=26147761 p=12 *)
Lemma bsim_517_01 : halts (TM_from_str "1RB1RA_1LC1RE_0LF1RD_0RB1LB_1LG0LC_---0LE_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54124183220 ops=26147761 p=12 *)
Lemma bsim_517_02 : halts (TM_from_str "1RB1RA_1LC1RG_0LE1RD_1LF0RB_---0LD_1RA1LD_1LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
