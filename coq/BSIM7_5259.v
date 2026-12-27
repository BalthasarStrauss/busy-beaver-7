(* BSIM7_5259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62109545576 ops=28733682 p=12 *)
Lemma bsim_5259_00 : halts (TM_from_str "1RB1LA_0LC1RE_0LA1RD_1LB1LF_0RF1RC_---0LG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28733698). vm_cast_no_check (eq_refl (Some true)). Qed.
