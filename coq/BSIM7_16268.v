(* BSIM7_16268.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=44570136957 ops=20045182 p=12 *)
Lemma bsim_16268_00 : ~ halts (TM_from_str "1RB0LG_1LC0LD_1RF1LA_0LF1RE_1RF0RC_1RA1LD_---0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20045198). vm_cast_no_check (eq_refl (Some false)). Qed.
