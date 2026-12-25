(* BSIM7_457.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=435695143688689 ops=60616904 p=12 *)
Lemma bsim_457_00 : halts (TM_from_str "1RB---_1LC0LG_0RD1RC_1RE0LA_1RF0RB_1LG1RA_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60616920). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=372197606601 ops=65811965 p=12 *)
Lemma bsim_457_01 : halts (TM_from_str "1RB0LE_1LC1LB_1RG0LD_0RE1LA_1LF1RD_0LB1RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65811981). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=698966896579310 ops=67050415 p=12 *)
Lemma bsim_457_02 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RA0RE_---0RF_0RG1LC_1LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67050431). vm_cast_no_check (eq_refl (Some true)). Qed.
