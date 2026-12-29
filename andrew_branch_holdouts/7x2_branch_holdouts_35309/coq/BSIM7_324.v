(* BSIM7_324.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34362100502 ops=635184 p=10 *)
Lemma bsim_324_00 : halts (TM_from_str "1RB0LC_1RC0RF_1LD1RE_1LF1LE_0RA0LD_1RG0RA_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 635200). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34362362739 ops=635184 p=10 *)
Lemma bsim_324_01 : halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1LF1LE_0RA0LD_1RG0LC_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 635200). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34362100501 ops=635184 p=10 *)
Lemma bsim_324_02 : halts (TM_from_str "1RB0LC_1RC0RG_1LD1RE_1LF1LE_0RA0LD_1RG0RA_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 635200). vm_cast_no_check (eq_refl (Some true)). Qed.
