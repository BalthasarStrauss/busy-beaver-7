(* BSIM7_17264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47495590809471 ops=24160897 p=12 *)
Lemma bsim_17264_00 : halts (TM_from_str "1RB1LG_1RC1RB_1LD0RE_0LA1LC_0LF0LC_0RA---_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24160913). vm_cast_no_check (eq_refl (Some true)). Qed.
