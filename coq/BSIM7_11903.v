(* BSIM7_11903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116136128693024 ops=33835657 p=12 *)
Lemma bsim_11903_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0LA_1RE1RG_1LF0RB_1LG0LG_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33835673). vm_cast_no_check (eq_refl (Some true)). Qed.
