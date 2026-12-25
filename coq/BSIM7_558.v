(* BSIM7_558.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 558) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125073511107 ops=41012355 p=12 *)
Lemma bsim_558_00 : halts (TM_from_str "1RB0RD_1LC1LG_1RA1LB_1RB1RE_0RD0LF_1RC1LA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41012371). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125073511286 ops=41012355 p=12 *)
Lemma bsim_558_01 : halts (TM_from_str "1RB1RE_1LC1LE_1RD1LB_0LF0RA_1LG0LF_1RC1LD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41012371). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=166723480574 ops=41012355 p=12 *)
Lemma bsim_558_02 : halts (TM_from_str "1RB1RE_1LC1LE_1RD1LB_1RB0RA_1LG0LF_1RC1LD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41012371). vm_cast_no_check (eq_refl (Some true)). Qed.
