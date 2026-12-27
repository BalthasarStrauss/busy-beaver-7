(* BSIM7_3498.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3498) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=43026798716 ops=24672773 p=6 *)
Lemma bsim_3498_00 : ~ halts (TM_from_str "1RB0RE_1RC1RG_1RD0LC_1LE1RA_0RF1LC_0LB0RD_---1LF") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 24672789). vm_cast_no_check (eq_refl (Some false)). Qed.
