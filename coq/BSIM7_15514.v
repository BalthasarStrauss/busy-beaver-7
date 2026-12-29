(* BSIM7_15514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63529965297888 ops=26639362 p=12 *)
Lemma bsim_15514_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_0LE1LF_1LA0RC_1LG---_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26639378). vm_cast_no_check (eq_refl (Some true)). Qed.
