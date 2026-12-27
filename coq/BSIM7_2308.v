(* BSIM7_2308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=342001553582607 ops=32212189 p=12 *)
Lemma bsim_2308_00 : halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RE1LG_0RF1LC_0LA0RE_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32212205). vm_cast_no_check (eq_refl (Some true)). Qed.
