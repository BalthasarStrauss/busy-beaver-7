(* BSIM7_7621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055912463697425 ops=417864942 p=12 *)
Lemma bsim_7621_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_---1LE_0LA0RA_1LE1LG_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 417864958). vm_cast_no_check (eq_refl (Some true)). Qed.
