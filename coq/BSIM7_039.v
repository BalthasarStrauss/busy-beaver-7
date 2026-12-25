(* BSIM7_039.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 39) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32701964598 ops=40419595 p=8 *)
Lemma bsim_039_00 : halts (TM_from_str "1RB1LF_1RC0LE_1LD0RB_1LA0LD_1RA1LB_0RG1LG_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40419611). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74568116146737 ops=40601960 p=12 *)
Lemma bsim_039_01 : halts (TM_from_str "1RB0LG_0LB1LC_0LD1LC_1RE1LA_0RF0RE_1LB1RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40601976). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45734285324 ops=40705700 p=12 *)
Lemma bsim_039_02 : halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_1LF0LE_---1LC_1LA0RD_0RG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40705716). vm_cast_no_check (eq_refl (Some true)). Qed.
