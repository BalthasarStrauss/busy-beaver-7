(* BSIM7_6179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27487896333939 ops=33232851 p=12 *)
Lemma bsim_6179_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LE---_0RB1RE_1LG0RB_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33232867). vm_cast_no_check (eq_refl (Some true)). Qed.
