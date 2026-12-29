(* BSIM7_563.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10899944851 ops=1147673 p=4 *)
Lemma bsim_563_00 : halts (TM_from_str "1RB0RA_1RC0RF_0LD0RG_---1LE_1LF0LF_1RA0LE_1LC0RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147689). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10899944853 ops=1147673 p=4 *)
Lemma bsim_563_01 : halts (TM_from_str "1RB0RA_1RC0RF_0LD0RG_---1LE_1LF0LF_1RA0LE_1LC0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147689). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10899944851 ops=1147673 p=4 *)
Lemma bsim_563_02 : halts (TM_from_str "1RB0RA_1RC0RF_0LD0RG_---1LE_1LF0LF_1RA0LE_1LC1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147689). vm_cast_no_check (eq_refl (Some true)). Qed.
