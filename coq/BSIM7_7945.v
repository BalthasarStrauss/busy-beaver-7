(* BSIM7_7945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9050943141475 ops=34481032 p=6 *)
Lemma bsim_7945_00 : halts (TM_from_str "1RB0LF_1LC0LG_1LD1LB_1LE---_1RF1RE_1RB0RE_1LF0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34481048). vm_cast_no_check (eq_refl (Some true)). Qed.
