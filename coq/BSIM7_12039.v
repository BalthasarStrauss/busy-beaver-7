(* BSIM7_12039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93202666203230 ops=33153955 p=12 *)
Lemma bsim_12039_00 : halts (TM_from_str "1RB0RC_0LC1LF_1RE1LD_0LE0LG_1RA1RE_0LA1RE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33153971). vm_cast_no_check (eq_refl (Some true)). Qed.
