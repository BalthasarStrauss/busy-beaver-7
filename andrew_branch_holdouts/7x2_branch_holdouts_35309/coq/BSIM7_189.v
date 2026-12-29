(* BSIM7_189.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10818359570 ops=487027 p=8 *)
Lemma bsim_189_00 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1LB0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487043). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359568 ops=487027 p=8 *)
Lemma bsim_189_01 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1LD0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487043). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359571 ops=487027 p=8 *)
Lemma bsim_189_02 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1LG0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487043). vm_cast_no_check (eq_refl (Some true)). Qed.
