(* BSIM7_12392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=98799408615 ops=38128635 p=12 *)
Lemma bsim_12392_00 : ~ halts (TM_from_str "1RB1LA_1RC1LG_1RD1RG_1LE0RC_---0LF_0LA1LE_1RC0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 38128651). vm_cast_no_check (eq_refl (Some false)). Qed.
