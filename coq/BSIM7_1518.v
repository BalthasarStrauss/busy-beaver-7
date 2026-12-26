(* BSIM7_1518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28633118111 ops=8257563 p=12 *)
Lemma bsim_1518_00 : halts (TM_from_str "1RB1RC_0RC0RD_1LA1LE_0LC0RB_0LF1LC_0LG---_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8257579). vm_cast_no_check (eq_refl (Some true)). Qed.
