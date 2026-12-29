(* BSIM7_920.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27969004724 ops=1567380 p=12 *)
Lemma bsim_920_00 : halts (TM_from_str "1RB0LF_0RC1RG_1RD0RG_0LE0RD_---1RF_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004723 ops=1567380 p=12 *)
Lemma bsim_920_01 : halts (TM_from_str "1RB0LF_0RC1RG_1RD0RG_0LE0RE_---1RF_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004723 ops=1567380 p=12 *)
Lemma bsim_920_02 : halts (TM_from_str "1RB0LF_0RC1RG_1RD0RG_0LE1RE_---1RF_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.
