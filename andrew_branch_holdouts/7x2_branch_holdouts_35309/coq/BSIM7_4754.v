(* BSIM7_4754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96980456651 ops=58084575 p=6 *)
Lemma bsim_4754_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LA1LG_0LF0RB_1LD---_0LA0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 58084591). vm_cast_no_check (eq_refl (Some true)). Qed.
