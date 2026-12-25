(* BSIM7_898.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20679595045318 ops=37285454 p=12 *)
Lemma bsim_898_00 : halts (TM_from_str "1RB1RG_1RC1RA_0LD1LA_---1LE_1LF1LE_1LG1LC_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37285470). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=138547263118594 ops=37592149 p=12 *)
Lemma bsim_898_01 : halts (TM_from_str "1RB0RB_1LC0RF_1LD0LC_1LE0LA_0RA0LG_1LA1RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37592165). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211106358363372 ops=37815285 p=12 *)
Lemma bsim_898_02 : halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_1LE1RD_1LA1LE_1RG0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815301). vm_cast_no_check (eq_refl (Some true)). Qed.
