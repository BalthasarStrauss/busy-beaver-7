(* BSIM7_360.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55793783273 ops=41003612 p=12 *)
Lemma bsim_360_00 : halts (TM_from_str "1RB1RD_0LC0RC_---0LD_1RE0RF_1RA1LE_1LG1RF_0LF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41003628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50686398781 ops=42984613 p=12 *)
Lemma bsim_360_01 : halts (TM_from_str "1RB1RE_1LC0RD_---1LA_1RA0RE_1RA0LF_1LC1LG_1LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42984629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101571985734027 ops=43740786 p=12 *)
Lemma bsim_360_02 : halts (TM_from_str "1RB0RG_1LC0RC_1RA0RD_---1LE_0LF0LE_1RC1LE_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
