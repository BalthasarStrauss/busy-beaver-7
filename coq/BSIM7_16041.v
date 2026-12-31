(* BSIM7_16041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33171212989485 ops=20173556 p=8 *)
Lemma bsim_16041_00 : halts (TM_from_str "1RB1LG_1RC1RA_1RD0RB_1LE0LC_---1LF_1RA0RD_0LD0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20173572). vm_cast_no_check (eq_refl (Some true)). Qed.
