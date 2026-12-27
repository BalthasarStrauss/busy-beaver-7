(* BSIM7_3085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14840448145835 ops=36927854 p=6 *)
Lemma bsim_3085_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RE_0LG0RA_1LC1LF_0LD---_1LA0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36927870). vm_cast_no_check (eq_refl (Some true)). Qed.
