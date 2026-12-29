(* BSIM7_5145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3289856582 ops=81200194 p=12 *)
Lemma bsim_5145_00 : ~ halts (TM_from_str "1RB1LA_1LC1LE_1RB1RD_0RG0RB_1RF0LA_---0RC_0LD0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 81200210). vm_cast_no_check (eq_refl (Some false)). Qed.
