(* BSIM7_432.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1310653744698643 ops=80799651 p=12 *)
Lemma bsim_432_00 : halts (TM_from_str "1RB0LA_1RC0RG_1RD1RC_0RE1RF_0LF0RB_1LA0LB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 80799667). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137433589276375 ops=85067148 p=9 *)
Lemma bsim_432_01 : halts (TM_from_str "1RB1RF_1LC0RD_1RD1LA_1LB1RE_1RA0RG_---0LC_0LA0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 85067164). vm_cast_no_check (eq_refl (Some true)). Qed.
