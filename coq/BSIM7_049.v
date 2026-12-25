(* BSIM7_049.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 49) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512661779572 ops=48110405 p=12 *)
Lemma bsim_049_00 : halts (TM_from_str "1RB0RE_0RC0LA_0LD0RA_1LE0RA_1RC0LF_0LG---_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=683497141418 ops=48110405 p=12 *)
Lemma bsim_049_01 : halts (TM_from_str "1RB1LB_0RC1LC_0LD0RA_1RE1LB_0LF---_0LC1LG_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3439324173718 ops=48154484 p=12 *)
Lemma bsim_049_02 : halts (TM_from_str "1RB1LD_1RC0RF_1LD---_1LA0LE_1LA1RE_0RG0LC_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48154500). vm_cast_no_check (eq_refl (Some true)). Qed.
