(* BSIM7_765.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20848479751993 ops=39030322 p=7 *)
Lemma bsim_765_00 : halts (TM_from_str "1RB0LC_1LC1RG_0LA1LD_0RE0LC_0RF1RD_1RA0RC_---0RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39030338). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29189659675240 ops=39125534 p=8 *)
Lemma bsim_765_01 : halts (TM_from_str "1RB1LF_1LC1RE_0LD0LD_1LA1RB_0RB1RE_0LG0LA_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5737909637920 ops=39186560 p=6 *)
Lemma bsim_765_02 : halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_---0LE_1RF0LF_1RG1LF_0RB1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39186576). vm_cast_no_check (eq_refl (Some true)). Qed.
