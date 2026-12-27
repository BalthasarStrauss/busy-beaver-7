(* BSIM7_4668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2485054447868 ops=25312262 p=4 *)
Lemma bsim_4668_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_1LA1RE_---0RC_0RG0LG_1LF0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25312278). vm_cast_no_check (eq_refl (Some true)). Qed.
