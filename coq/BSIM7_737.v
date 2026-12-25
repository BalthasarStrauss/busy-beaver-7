(* BSIM7_737.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240899823 ops=28113032 p=12 *)
Lemma bsim_737_00 : halts (TM_from_str "1RB0RE_1LC0RF_1LD1LD_1RA0LB_---1RD_0RG0LB_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28113048). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52157509533971 ops=28229155 p=12 *)
Lemma bsim_737_01 : halts (TM_from_str "1RB1RC_0LA1RF_0RD---_1LE0RG_0LF0LE_1RA1LE_0RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28229171). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20865731415092 ops=28281705 p=12 *)
Lemma bsim_737_02 : halts (TM_from_str "1RB0RE_0RC0RA_0LD1LA_1LE0LB_0LF1LC_1LG0LC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28281721). vm_cast_no_check (eq_refl (Some true)). Qed.
