(* BSIM7_161.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14129955775 ops=478985 p=10 *)
Lemma bsim_161_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0RC_1LE0RC_1LF---_1LD0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479001). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14129955774 ops=478985 p=10 *)
Lemma bsim_161_01 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0RC_1LE0RC_1LF---_1RE0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479001). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15896250506 ops=478985 p=10 *)
Lemma bsim_161_02 : halts (TM_from_str "1RB0LC_0RC1RD_1LA0RC_1LE1LC_---1LF_0LE0LG_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479001). vm_cast_no_check (eq_refl (Some true)). Qed.
