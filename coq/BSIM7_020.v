(* BSIM7_020.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 20) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56550391682114 ops=27680165 p=10 *)
Lemma bsim_020_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD1RC_1LE0LC_1RB0LF_0LE1LG_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27680181). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68871653477 ops=28066152 p=12 *)
Lemma bsim_020_01 : halts (TM_from_str "1RB1RG_0LC1LB_1LF1LD_1RE0RB_0RB1RD_1RG1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8688716165443 ops=28429626 p=12 *)
Lemma bsim_020_02 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_1LC1LB_1RF0RG_1RC0LF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28429642). vm_cast_no_check (eq_refl (Some true)). Qed.
