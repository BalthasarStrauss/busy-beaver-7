(* BSIM7_7306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28826694243 ops=31797257 p=12 *)
Lemma bsim_7306_00 : halts (TM_from_str "1RB0LB_0RC1RE_1RD1LA_0LC0RA_1LF1RG_1RC0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31797273). vm_cast_no_check (eq_refl (Some true)). Qed.
