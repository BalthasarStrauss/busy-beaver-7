(* BSIM7_732.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92342406331 ops=1507565 p=12 *)
Lemma bsim_732_00 : halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1RB_1RB0RE_0LD0LG_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195447 ops=1507565 p=12 *)
Lemma bsim_732_01 : halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA1RB_1RB0RE_1RC0LG_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023533 ops=1507565 p=12 *)
Lemma bsim_732_02 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_0RE1LE_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.
