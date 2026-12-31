(* BSIM7_18335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126079306827 ops=22878642 p=9 *)
Lemma bsim_18335_00 : halts (TM_from_str "1RB0LD_0RC1RA_1LC0RA_1LE1LG_0LA0LF_0LA0LE_---1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.
