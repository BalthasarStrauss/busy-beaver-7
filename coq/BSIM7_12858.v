(* BSIM7_12858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68511401931756 ops=30841217 p=12 *)
Lemma bsim_12858_00 : halts (TM_from_str "1RB1RA_0RC0LC_1LD0RA_1RE1LF_1RE1RC_---0LG_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30841233). vm_cast_no_check (eq_refl (Some true)). Qed.
