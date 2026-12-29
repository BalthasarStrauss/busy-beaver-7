(* BSIM7_564.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10899944851 ops=1147673 p=4 *)
Lemma bsim_564_00 : halts (TM_from_str "1RB0RA_1RC0RF_0LD0RG_---1LE_1LF0LF_1RA0LE_1LC1RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147689). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10899205471 ops=1147838 p=4 *)
Lemma bsim_564_01 : halts (TM_from_str "1RB0RA_0RC0LA_1RD---_1RE0RE_1LF0RD_1LG0LF_0LB0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147854). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10899205470 ops=1147838 p=4 *)
Lemma bsim_564_02 : halts (TM_from_str "1RB1LB_0RC0LA_1RD---_1RE0RE_1LF0RD_1LG0LF_0LB0LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1147854). vm_cast_no_check (eq_refl (Some true)). Qed.
