(* BSIM7_138.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112116592782 ops=32446460 p=12 *)
Lemma bsim_138_00 : halts (TM_from_str "1RB0LB_0RC0RD_1LB1LA_1LE1RD_1RC1LF_1LG0LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32446476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203590095534197 ops=63280359 p=12 *)
Lemma bsim_138_01 : halts (TM_from_str "1RB0RF_0LC0RC_0LA0RD_1RE---_1LF1RA_1LG0LF_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63280375). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=148019824202 ops=86333522 p=12 *)
Lemma bsim_138_02 : halts (TM_from_str "1RB0LE_1RC0RC_1LD0RG_---1LA_1RE1LF_1LA1LF_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86333538). vm_cast_no_check (eq_refl (Some true)). Qed.
