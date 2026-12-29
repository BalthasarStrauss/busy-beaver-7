(* BSIM7_595.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163262992697 ops=1367249 p=12 *)
Lemma bsim_595_00 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1367265). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=163262992699 ops=1367249 p=12 *)
Lemma bsim_595_01 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_1RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1367265). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128481226743 ops=1377405 p=12 *)
Lemma bsim_595_02 : halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_0RA0LA_1LF1RB_0LA0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1377421). vm_cast_no_check (eq_refl (Some true)). Qed.
