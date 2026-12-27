(* BSIM7_7140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=224873086281 ops=26700473 p=6 *)
Lemma bsim_7140_00 : halts (TM_from_str "1RB---_1LC1LF_0LG1RD_1RF1RE_1LB1RC_0LB0RD_0LA1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26700489). vm_cast_no_check (eq_refl (Some true)). Qed.
