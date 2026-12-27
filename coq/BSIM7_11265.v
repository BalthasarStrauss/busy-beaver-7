(* BSIM7_11265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88455017347 ops=46776969 p=6 *)
Lemma bsim_11265_00 : halts (TM_from_str "1RB1RD_0LC0RC_0RA1LD_1RE0LF_1RB1RA_---0LG_1LB1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46776985). vm_cast_no_check (eq_refl (Some true)). Qed.
