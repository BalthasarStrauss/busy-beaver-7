(* BSIM7_325.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34362362740 ops=635184 p=10 *)
Lemma bsim_325_00 : halts (TM_from_str "1RB0LC_1RC1RF_1LD1RE_1LF1LE_0RA0LD_1RG0LC_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 635200). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34362100502 ops=635184 p=10 *)
Lemma bsim_325_01 : halts (TM_from_str "1RB0LC_1RC1RF_1LD1RE_1LF1LE_0RA0LD_1RG0RA_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 635200). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34362362739 ops=635184 p=10 *)
Lemma bsim_325_02 : halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_1LF1LE_0RA0LD_1RG0LC_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 635200). vm_cast_no_check (eq_refl (Some true)). Qed.
