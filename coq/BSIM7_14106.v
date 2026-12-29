(* BSIM7_14106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=41043250313 ops=23752586 p=12 *)
Lemma bsim_14106_00 : ~ halts (TM_from_str "1RB0LD_0RC1RA_1RD1LA_1LE1LA_0RG0LF_1RD1LF_---1RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 23752602). vm_cast_no_check (eq_refl (Some false)). Qed.
