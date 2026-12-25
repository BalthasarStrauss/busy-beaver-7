(* BSIM7_571.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125608968482 ops=48031184 p=12 *)
Lemma bsim_571_00 : halts (TM_from_str "1RB0RD_1RC1LF_1RD1RC_1LE1RF_1LB1LD_0LE1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031200). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125631687236 ops=48031184 p=12 *)
Lemma bsim_571_01 : halts (TM_from_str "1RB1LE_1RC1LF_1LD1RE_1LA1LC_0LD0LF_---1RG_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031200). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125608974042 ops=48031184 p=12 *)
Lemma bsim_571_02 : halts (TM_from_str "1RB1LG_1LC1RB_---1RD_0RE1RE_1LF1RG_1LA1LE_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031200). vm_cast_no_check (eq_refl (Some true)). Qed.
