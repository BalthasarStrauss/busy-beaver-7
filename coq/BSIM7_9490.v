(* BSIM7_9490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30858295877111 ops=42571491 p=12 *)
Lemma bsim_9490_00 : halts (TM_from_str "1RB0RE_0LC0RE_0LG1LD_1LA1LF_1RF1RA_0LD1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42571507). vm_cast_no_check (eq_refl (Some true)). Qed.
