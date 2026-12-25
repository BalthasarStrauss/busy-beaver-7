(* BSIM7_160.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921231357 ops=21212258 p=12 *)
Lemma bsim_160_00 : halts (TM_from_str "1RB1RB_0RC0RD_0LD1RF_1LE1LC_0RA1LD_1RG0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42612759325218 ops=21573357 p=12 *)
Lemma bsim_160_01 : halts (TM_from_str "1RB0LA_1LC1RE_1LA0LD_1LC0LF_---1LF_1RG0RF_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21573373). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87639831511007 ops=34103007 p=7 *)
Lemma bsim_160_02 : halts (TM_from_str "1RB1RB_0RC1LD_1LB0LD_1LE0RD_1RA0LF_0LB1LG_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
