(* BSIM7_355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=223451047345 ops=66502472 p=12 *)
Lemma bsim_355_00 : ~ halts (TM_from_str "1RB0LF_1LC1RE_1LA1LD_0LC0LB_0RB0RC_0LG1LE_---0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 66502488). vm_cast_no_check (eq_refl (Some false)). Qed.
