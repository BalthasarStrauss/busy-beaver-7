(* BSIM7_17808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86512595826 ops=22476179 p=12 *)
Lemma bsim_17808_00 : halts (TM_from_str "1RB1LD_1LC1RD_0LG0RD_0RB1RE_1LF0RB_---1RB_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22476195). vm_cast_no_check (eq_refl (Some true)). Qed.
