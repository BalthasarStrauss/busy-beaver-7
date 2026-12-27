(* BSIM7_11017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53214054418 ops=21211789 p=12 *)
Lemma bsim_11017_00 : halts (TM_from_str "1RB1LC_0LA---_0LD1RD_0RE1LG_1RF1RD_0LA1RE_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
