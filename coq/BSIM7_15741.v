(* BSIM7_15741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=58140602140387 ops=27289492 p=12 *)
Lemma bsim_15741_00 : ~ halts (TM_from_str "1RB0RE_0RC0RD_1LC1LA_0RB1RA_0RF0LC_0RG0RA_1RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 27289508). vm_cast_no_check (eq_refl (Some false)). Qed.
