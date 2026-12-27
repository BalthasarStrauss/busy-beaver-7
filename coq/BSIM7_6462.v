(* BSIM7_6462.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73730410719 ops=31317326 p=12 *)
Lemma bsim_6462_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LE1LF_1RC1LA_1LG1LC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31317342). vm_cast_no_check (eq_refl (Some true)). Qed.
