(* BSIM7_9174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=89312713241 ops=33478243 p=12 *)
Lemma bsim_9174_00 : ~ halts (TM_from_str "1RB0RE_1RC1LB_1LD0RA_---0LC_1LF1LG_1LE0LA_1RA0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 33478259). vm_cast_no_check (eq_refl (Some false)). Qed.
