(* BSIM7_118.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180762786925966 ops=27610129 p=12 *)
Lemma bsim_118_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD1RA_---1RE_1RG0RF_1LF1LB_1LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27610145). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=55949850540266 ops=36152219 p=12 *)
Lemma bsim_118_01 : halts (TM_from_str "1RB0LG_0RC1RC_1LC0RD_0RG1LE_0RF1LA_---1RA_1RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36152235). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39334840484 ops=38041601 p=12 *)
Lemma bsim_118_02 : halts (TM_from_str "1RB0RD_1RC0RF_1LD1LC_1RE0LC_---1RB_0RG1RA_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38041617). vm_cast_no_check (eq_refl (Some true)). Qed.
