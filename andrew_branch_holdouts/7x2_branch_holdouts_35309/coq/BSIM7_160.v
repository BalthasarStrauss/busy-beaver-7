(* BSIM7_160.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12004111855 ops=478714 p=12 *)
Lemma bsim_160_00 : halts (TM_from_str "1RB1RG_1RC0LE_1RD1LF_1RE1RF_1LB1LE_---1RA_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 478730). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14129955775 ops=478985 p=10 *)
Lemma bsim_160_01 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0RC_1LE0RC_1LF---_0LD0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479001). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14129955774 ops=478985 p=10 *)
Lemma bsim_160_02 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0RC_1LE0RC_1LF---_0RE0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479001). vm_cast_no_check (eq_refl (Some true)). Qed.
