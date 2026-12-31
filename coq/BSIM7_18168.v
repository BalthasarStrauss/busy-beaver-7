(* BSIM7_18168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5999339893222 ops=21596045 p=8 *)
Lemma bsim_18168_00 : halts (TM_from_str "1RB0LD_1RC1RC_1LA0RE_0LG1LE_0LF0RA_1RA---_1LC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21596061). vm_cast_no_check (eq_refl (Some true)). Qed.
