(* BSIM7_332.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127490244369293 ops=41717797 p=12 *)
Lemma bsim_332_00 : halts (TM_from_str "1RB0LB_0LC0RE_0RE1LD_0LC1LF_1LF0RF_1LA1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41717813). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108358102232 ops=51796309 p=12 *)
Lemma bsim_332_01 : halts (TM_from_str "1RB0RG_0LC1RA_0LF1RD_0RE1LG_1LC1RD_0RA0LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51796325). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=381773851970 ops=52913264 p=12 *)
Lemma bsim_332_02 : halts (TM_from_str "1RB1LD_0RC0LF_0RD1RC_1LE0LA_1LB0LA_0LG1LD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52913280). vm_cast_no_check (eq_refl (Some true)). Qed.
