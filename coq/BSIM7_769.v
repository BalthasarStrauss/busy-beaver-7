(* BSIM7_769.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124772681564 ops=40240683 p=8 *)
Lemma bsim_769_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LE0LA_1LF0LG_0LC---_0RE1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40240699). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114541747476540 ops=40243054 p=12 *)
Lemma bsim_769_01 : halts (TM_from_str "1RB0LA_0RC0RG_1RD0RF_0LE1RA_---1LF_0LA1LD_1RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40243070). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=230078027552627 ops=40280924 p=11 *)
Lemma bsim_769_02 : halts (TM_from_str "1RB0LA_0RC0RG_1LD0RF_0LE1RF_---1LF_1RB1RA_1RD0RB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 40280940). vm_cast_no_check (eq_refl (Some true)). Qed.
