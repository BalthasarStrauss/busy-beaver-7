(* BSIM7_13402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=81761012865 ops=32033980 p=6 *)
Lemma bsim_13402_00 : ~ halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_0RB1RE_1RB0LG_1LC---_1LE1LG") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 32033996). vm_cast_no_check (eq_refl (Some false)). Qed.
