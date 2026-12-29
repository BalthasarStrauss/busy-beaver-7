(* BSIM7_562.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76460378463 ops=1147104 p=12 *)
Lemma bsim_562_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1147120). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10899944851 ops=1147673 p=4 *)
Lemma bsim_562_01 : halts (TM_from_str "1RB0RA_1RC0RF_0LD0RG_---1LE_1LF0LF_1RA0LE_1LC0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147689). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10899944852 ops=1147673 p=4 *)
Lemma bsim_562_02 : halts (TM_from_str "1RB0RA_1RC0RF_0LD0RG_---1LE_1LF0LF_1RA0LE_1LC0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147689). vm_cast_no_check (eq_refl (Some true)). Qed.
