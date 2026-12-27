(* BSIM7_10187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119984781726501 ops=39932304 p=7 *)
Lemma bsim_10187_00 : halts (TM_from_str "1RB1LB_0LC1LD_1RF1LD_1LE0RD_1LC0LB_1RG0LA_---1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39932320). vm_cast_no_check (eq_refl (Some true)). Qed.
