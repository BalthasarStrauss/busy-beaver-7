(* BSIM7_4761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59741111851273 ops=21969054 p=12 *)
Lemma bsim_4761_00 : halts (TM_from_str "1RB1LC_1LC0RB_1LF1LD_0LE0LA_1LB0LB_1RG0LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21969070). vm_cast_no_check (eq_refl (Some true)). Qed.
