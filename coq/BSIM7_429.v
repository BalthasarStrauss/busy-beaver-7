(* BSIM7_429.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71879407227819 ops=20183672 p=12 *)
Lemma bsim_429_00 : halts (TM_from_str "1RB1LE_1LC0RC_0RF0RD_1RG1RE_1RC0LE_1LF1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20183688). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47052207804714 ops=25592629 p=10 *)
Lemma bsim_429_01 : halts (TM_from_str "1RB0LE_1LC1RB_1LG0RD_1RE1RD_1RF0LE_0RB0RC_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25592645). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34856721378760 ops=29329898 p=12 *)
Lemma bsim_429_02 : halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1RC1LF_1RA0RE_0LB1LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29329914). vm_cast_no_check (eq_refl (Some true)). Qed.
