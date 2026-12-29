(* BSIM7_11589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=125425124001975 ops=34253362 p=12 *)
Lemma bsim_11589_00 : ~ halts (TM_from_str "1RB1LD_1LC0RG_0LA1RD_---0RE_1LF1RA_1LF1LB_0RB0LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34253378). vm_cast_no_check (eq_refl (Some false)). Qed.
