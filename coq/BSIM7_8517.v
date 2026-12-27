(* BSIM7_8517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=8368637061478 ops=8834070 p=12 *)
Lemma bsim_8517_00 : ~ halts (TM_from_str "1RB0LF_1LB0LC_1RD1RG_1RE0RF_1LA1LF_0RE0LA_1RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8834086). vm_cast_no_check (eq_refl (Some false)). Qed.
