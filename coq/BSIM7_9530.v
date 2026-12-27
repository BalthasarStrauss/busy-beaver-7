(* BSIM7_9530.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97491788302488 ops=42642584 p=10 *)
Lemma bsim_9530_00 : halts (TM_from_str "1RB0LF_1RC1LF_1RD0RA_0RE1LG_1LA1RG_0LA1LB_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42642600). vm_cast_no_check (eq_refl (Some true)). Qed.
