(* BSIM7_12764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=304238050363724 ops=39400871 p=12 *)
Lemma bsim_12764_00 : halts (TM_from_str "1RB1LF_1LC1LF_1LE0LD_1LB1RG_1LA---_1RG0LF_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39400887). vm_cast_no_check (eq_refl (Some true)). Qed.
