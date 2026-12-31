(* BSIM7_16764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31450026910 ops=22979237 p=12 *)
Lemma bsim_16764_00 : halts (TM_from_str "1RB0RE_0RC1RC_1LD1RA_1LB0LB_1LF1RE_1LG0LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22979253). vm_cast_no_check (eq_refl (Some true)). Qed.
