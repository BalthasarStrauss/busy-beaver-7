(* BSIM7_8659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=276036761620501 ops=40306005 p=8 *)
Lemma bsim_8659_00 : ~ halts (TM_from_str "1RB1LC_1RC1RF_0LD0RD_1LA1LE_1RG0LA_0RB0RE_---0LD") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 40306021). vm_cast_no_check (eq_refl (Some false)). Qed.
