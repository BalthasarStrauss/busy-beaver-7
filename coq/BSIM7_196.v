(* BSIM7_196.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 196) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109380064328 ops=31964562 p=12 *)
Lemma bsim_196_00 : halts (TM_from_str "1RB0RG_0LC1RA_---1LD_0LE1LE_1LF1RB_0RB1LG_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31964578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=481784578350 ops=33177853 p=12 *)
Lemma bsim_196_01 : halts (TM_from_str "1RB0LC_0RC1LE_1RD1LC_1RE0RE_1LF0LA_1LG0RB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33177869). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25538638248159 ops=33194281 p=12 *)
Lemma bsim_196_02 : halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_1LE0LF_1RA0LF_1LG0RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
