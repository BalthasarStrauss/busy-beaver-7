(* BSIM7_430.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528143631 ops=806934 p=12 *)
Lemma bsim_430_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51526859611 ops=807208 p=12 *)
Lemma bsim_430_01 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE0LG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51526859611 ops=807208 p=12 *)
Lemma bsim_430_02 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RD0RF_0RE0RG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 807224). vm_cast_no_check (eq_refl (Some true)). Qed.
