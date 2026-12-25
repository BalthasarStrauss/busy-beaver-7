(* BSIM7_781.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91783425234 ops=42488410 p=12 *)
Lemma bsim_781_00 : halts (TM_from_str "1RB0LD_0LC1LE_0RA1LC_1LE1LA_0RF1RG_1RC1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42488426). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46972441900131 ops=42564564 p=12 *)
Lemma bsim_781_01 : halts (TM_from_str "1RB0LF_1RC1RC_1RD0RB_1LE1LG_---0LF_1LG1LD_1RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42564580). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=121214353154 ops=42568273 p=12 *)
Lemma bsim_781_02 : halts (TM_from_str "1RB1RG_0RC0RA_1LD1LC_1RE0LF_0LC1RD_1LA0RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42568289). vm_cast_no_check (eq_refl (Some true)). Qed.
