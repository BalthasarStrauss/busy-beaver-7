(* BSIM7_2684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=5949394096 ops=19552062 p=9 *)
Lemma bsim_2684_00 : ~ halts (TM_from_str "1RB0LG_0RC1RF_0RD1LB_0LE0RB_1LF---_1LA1RA_1LD0LD") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 19552078). vm_cast_no_check (eq_refl (Some false)). Qed.
