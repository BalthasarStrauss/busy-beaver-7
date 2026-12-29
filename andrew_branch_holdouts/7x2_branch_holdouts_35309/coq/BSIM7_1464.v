(* BSIM7_1464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=11651546970 ops=2539538 p=8 *)
Lemma bsim_1464_00 : ~ halts (TM_from_str "1RB---_0LC0LF_0LD1LC_1RE1RG_1RF0RE_1LB0RD_0LB1RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 2539554). vm_cast_no_check (eq_refl (Some false)). Qed.
