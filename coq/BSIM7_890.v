(* BSIM7_890.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23795708348 ops=32523473 p=6 *)
Lemma bsim_890_00 : halts (TM_from_str "1RB0RG_0RC1RA_1LD1LF_1LE---_0LA0LC_0LB1LE_1LB0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32523489). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4312139493604 ops=32599635 p=10 *)
Lemma bsim_890_01 : halts (TM_from_str "1RB0LA_1RC0RA_1LD0RB_1LE0LC_1LF1LC_1RC1RG_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32599651). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35115659342891 ops=32845852 p=12 *)
Lemma bsim_890_02 : halts (TM_from_str "1RB0RC_1LC1LF_1RG1RD_1RC0LE_---1LA_0LE1LB_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32845868). vm_cast_no_check (eq_refl (Some true)). Qed.
