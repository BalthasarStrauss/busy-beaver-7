(* BSIM7_002.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241862844547710 ops=20505243 p=12 *)
Lemma bsim_002_00 : halts (TM_from_str "1RB0LF_1RC0RD_1LD0RG_---1LE_1RA0LF_0LE1LB_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505259). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46326974021 ops=20605094 p=12 *)
Lemma bsim_002_01 : halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0LE0LC_0RB1LF_0LG0LB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20605110). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49178237801 ops=20638361 p=12 *)
Lemma bsim_002_02 : halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1LA0LF_1RB1LF_1LE0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20638377). vm_cast_no_check (eq_refl (Some true)). Qed.
