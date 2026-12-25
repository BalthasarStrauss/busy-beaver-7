(* BSIM7_699.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35115659342734 ops=32743847 p=12 *)
Lemma bsim_699_00 : halts (TM_from_str "1RB0LC_1RC1LG_1LD1RE_1LA1LC_1LD1LF_---0RA_1RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7995695387259 ops=32888090 p=12 *)
Lemma bsim_699_01 : halts (TM_from_str "1RB0RB_1LC0RE_0LG0RD_---1LE_1LF0RA_1RA0LC_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32888106). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=98958056632489 ops=33028517 p=12 *)
Lemma bsim_699_02 : halts (TM_from_str "1RB0LA_0LC1RD_1LA1LC_0RE1RE_0RF0LF_1LG0RB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33028533). vm_cast_no_check (eq_refl (Some true)). Qed.
