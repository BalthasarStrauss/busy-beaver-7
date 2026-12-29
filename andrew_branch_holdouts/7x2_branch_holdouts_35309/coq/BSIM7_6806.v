(* BSIM7_6806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=5197571892305 ops=211873501 p=7 *)
Lemma bsim_6806_00 : ~ halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_1LF1RE_0RB1RD_0LG1RG_---1RA") c0.
Proof. apply (accel_nonhalts _ 7 (N.to_nat 200000) 211873517). vm_cast_no_check (eq_refl (Some false)). Qed.
