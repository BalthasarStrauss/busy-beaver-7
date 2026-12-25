(* BSIM7_987.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21487105224787 ops=33125119 p=4 *)
Lemma bsim_987_00 : halts (TM_from_str "1RB0RB_1LC0RA_1LC0LD_1LE1RC_0LF0LG_1LA1LF_0LD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 33125135). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66275674758 ops=33414495 p=12 *)
Lemma bsim_987_01 : halts (TM_from_str "1RB0LD_1LC0LG_1LD0LB_0RE1LF_1RF1RE_1LD0RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33414511). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=154619116258893 ops=33454591 p=12 *)
Lemma bsim_987_02 : halts (TM_from_str "1RB1LD_0RC0RD_1RD1LC_1LE1RB_1LC1LF_0LE1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33454607). vm_cast_no_check (eq_refl (Some true)). Qed.
