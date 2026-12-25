(* BSIM7_577.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146805961661 ops=50779600 p=12 *)
Lemma bsim_577_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_0LA1LD_1RG1RB_1RE0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50779616). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203432086144 ops=51296035 p=12 *)
Lemma bsim_577_01 : halts (TM_from_str "1RB0RG_0RC0RE_0LD1RA_1LE1LC_1RF1LD_---1RB_1RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51296051). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=93648904366 ops=51386456 p=12 *)
Lemma bsim_577_02 : ~ halts (TM_from_str "1RB0LC_1LC1RC_0LD1LA_---1LE_0LF0LE_1RF0RG_1RG1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 51386472). vm_cast_no_check (eq_refl (Some false)). Qed.
