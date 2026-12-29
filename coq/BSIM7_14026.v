(* BSIM7_14026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=44562776667 ops=20045182 p=12 *)
Lemma bsim_14026_00 : ~ halts (TM_from_str "1RB0LF_1LC1RD_1RE1LA_1RA0RC_1RA1LG_---0LE_0LE1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 20045198). vm_cast_no_check (eq_refl (Some false)). Qed.
