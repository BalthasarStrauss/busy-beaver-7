(* BSIM7_382.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54137108209 ops=26147761 p=12 *)
Lemma bsim_382_00 : halts (TM_from_str "1RB1RA_1LC1RD_0LF1RD_1LG0LE_0RB1RE_---0LD_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54188909001 ops=26433871 p=12 *)
Lemma bsim_382_01 : halts (TM_from_str "1RB1LF_0RC1RB_0LD1RG_1LE1RG_---0LF_1LA0RD_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83221433490 ops=31417829 p=12 *)
Lemma bsim_382_02 : halts (TM_from_str "1RB1RC_1LC0LA_0RA0LD_1LE0LA_1RF1RG_1LA1RE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.
