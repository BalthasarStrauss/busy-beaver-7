(* BSIM7_9614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=34443310262 ops=24672773 p=6 *)
Lemma bsim_9614_00 : ~ halts (TM_from_str "1RB0RE_1RC0RG_1RD0LC_1LE1RA_0RF1LC_0LB0RD_---1RA") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 24672789). vm_cast_no_check (eq_refl (Some false)). Qed.
