(* BSIM7_134.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=17022931700 ops=535573 p=8 *)
Lemma bsim_134_00 : ~ halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---1LE") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=17022931703 ops=535573 p=8 *)
Lemma bsim_134_01 : halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=17022931700 ops=535573 p=8 *)
Lemma bsim_134_02 : ~ halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_---1RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some false)). Qed.
