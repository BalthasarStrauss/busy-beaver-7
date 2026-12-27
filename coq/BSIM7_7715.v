(* BSIM7_7715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62096719650 ops=28733682 p=12 *)
Lemma bsim_7715_00 : halts (TM_from_str "1RB1LA_1LB1RC_0RF1RD_0LA1RE_1LB1LF_---0LG_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28733698). vm_cast_no_check (eq_refl (Some true)). Qed.
