(* BSIM7_1935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=56105326913 ops=28008446 p=8 *)
Lemma bsim_1935_00 : ~ halts (TM_from_str "1RB1LE_1RC1RF_0RD1LA_1LD0RE_0LB0LA_1RG1RD_---1RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 28008462). vm_cast_no_check (eq_refl (Some false)). Qed.
