(* BSIM7_9234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29189659675204 ops=41514162 p=8 *)
Lemma bsim_9234_00 : halts (TM_from_str "1RB1LF_1LC1RE_1LC0LD_1LA1RC_0RB1RE_1LG0LA_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514178). vm_cast_no_check (eq_refl (Some true)). Qed.
