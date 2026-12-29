(* BSIM7_326.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34362100501 ops=635184 p=10 *)
Lemma bsim_326_00 : halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_1LF1LE_0RA0LD_1RG0RA_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 635200). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49636195057 ops=635666 p=12 *)
Lemma bsim_326_01 : halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB0LD_1RA1RF_1RC1LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 635682). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68726037713 ops=636834 p=12 *)
Lemma bsim_326_02 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0LF_1LE1RE_1RA0LG_1RG1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 636850). vm_cast_no_check (eq_refl (Some true)). Qed.
