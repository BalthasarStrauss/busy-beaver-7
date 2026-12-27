(* BSIM7_7662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28538033511 ops=27192497 p=6 *)
Lemma bsim_7662_00 : halts (TM_from_str "1RB0LF_0RC1RE_0LD0RB_0RE1LG_1LA1RB_1LC1LF_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27192513). vm_cast_no_check (eq_refl (Some true)). Qed.
