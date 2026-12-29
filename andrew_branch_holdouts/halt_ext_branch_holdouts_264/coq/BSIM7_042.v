(* BSIM7_042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 42) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110830009123 ops=58084575 p=6 *)
Lemma bsim_042_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LA1LG_1LF0RB_1RA---_0LA0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 58084591). vm_cast_no_check (eq_refl (Some true)). Qed.
