(* BSIM7_18540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114133186394765 ops=22648814 p=12 *)
Lemma bsim_18540_00 : halts (TM_from_str "1RB0LA_0RC1RG_0RD1RC_1LE1RA_0LF1LG_0LG1LD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22648830). vm_cast_no_check (eq_refl (Some true)). Qed.
