(* BSIM7_2399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70592351845 ops=33189778 p=6 *)
Lemma bsim_2399_00 : halts (TM_from_str "1RB1LB_1LC0LF_0LA0LD_1LE0RB_1LF0RE_1RD1RG_---0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33189794). vm_cast_no_check (eq_refl (Some true)). Qed.
