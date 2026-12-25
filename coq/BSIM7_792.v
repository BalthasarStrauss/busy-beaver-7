(* BSIM7_792.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66517568929 ops=21211789 p=12 *)
Lemma bsim_792_00 : halts (TM_from_str "1RB1RG_0LC1RA_---1LD_0LE1RE_0RA1LF_1LC0LA_0LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=82585406756520 ops=21300622 p=12 *)
Lemma bsim_792_01 : halts (TM_from_str "1RB0RA_1RC0RE_1LD0RF_1LE0LD_1RC0RG_1RG---_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21300638). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37934155624375 ops=21415870 p=10 *)
Lemma bsim_792_02 : halts (TM_from_str "1RB0LG_0RC1RE_1LD1RF_1RB0RA_1LC---_0RA1RC_1LA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
