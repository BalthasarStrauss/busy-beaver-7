(* BSIM7_955.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 955) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23212051895 ops=22311134 p=10 *)
Lemma bsim_955_00 : halts (TM_from_str "1RB1LE_1RC0LD_1RD0LA_0LC0RF_1LG1LC_1RB1RG_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12433189558612 ops=22336072 p=8 *)
Lemma bsim_955_01 : halts (TM_from_str "1RB1RE_1LC1RA_1RA0LD_1LC1LD_1RF0RB_---0RG_1RA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22336088). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49691471348 ops=22379501 p=12 *)
Lemma bsim_955_02 : halts (TM_from_str "1RB1LD_1RC1RE_0LA1RB_0LE0LB_0RB1LF_1LG0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
