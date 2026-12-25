(* BSIM7_1174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=32209949737 ops=21360999 p=12 *)
Lemma bsim_1174_00 : ~ halts (TM_from_str "1RB0RE_0LC0LF_1RD1LB_1RA1RG_0RC1RE_0LA1LF_0LB---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21361015). vm_cast_no_check (eq_refl (Some false)). Qed.
