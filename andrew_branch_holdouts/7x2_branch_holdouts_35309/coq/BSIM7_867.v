(* BSIM7_867.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123120539208 ops=1547597 p=12 *)
Lemma bsim_867_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE0LG_1LA0RC_0LE0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123120539208 ops=1547597 p=12 *)
Lemma bsim_867_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0LE0LG_1LA0RC_0LE0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900433774 ops=1547597 p=12 *)
Lemma bsim_867_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF0RA_1LE0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547613). vm_cast_no_check (eq_refl (Some true)). Qed.
