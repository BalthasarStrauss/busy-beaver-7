(* BSIM7_744.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18092349669641 ops=31104580 p=12 *)
Lemma bsim_744_00 : halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RD_1RC1LF_1RG0LA_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31104596). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41857758642068 ops=31453093 p=12 *)
Lemma bsim_744_01 : halts (TM_from_str "1RB1LE_1RC1RG_0RD1RB_1RE1RF_1LA1RF_---0LA_0LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31453109). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50995681413183 ops=31507405 p=12 *)
Lemma bsim_744_02 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RC_1LG---_1LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31507421). vm_cast_no_check (eq_refl (Some true)). Qed.
