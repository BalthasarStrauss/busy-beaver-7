(* BSIM7_857.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75347612035008 ops=47907259 p=12 *)
Lemma bsim_857_00 : halts (TM_from_str "1RB0RB_1LC1RA_1RB1LD_1LE0LF_1RA1LB_1LD1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47907275). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75347612035068 ops=47907259 p=12 *)
Lemma bsim_857_01 : halts (TM_from_str "1RB0RB_1LC1RA_1RB1LD_1LE0LF_1RE1LB_1LD1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47907275). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=221550087964652 ops=48006555 p=7 *)
Lemma bsim_857_02 : halts (TM_from_str "1RB---_0LC1RD_1LD0RC_1LE0RD_1LF0LG_1RB1LG_0LA1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 48006571). vm_cast_no_check (eq_refl (Some true)). Qed.
