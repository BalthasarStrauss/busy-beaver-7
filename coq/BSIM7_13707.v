(* BSIM7_13707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66528245412 ops=21211790 p=12 *)
Lemma bsim_13707_00 : halts (TM_from_str "1RB1RC_0LC1RA_0LG1LD_0LE1RE_0RA1LF_1LC0LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211806). vm_cast_no_check (eq_refl (Some true)). Qed.
