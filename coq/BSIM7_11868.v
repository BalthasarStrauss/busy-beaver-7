(* BSIM7_11868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84173561209 ops=31002279 p=12 *)
Lemma bsim_11868_00 : halts (TM_from_str "1RB0RB_1LC1RE_0LB0LD_0RA---_0RF1LG_0LG1RA_1LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002295). vm_cast_no_check (eq_refl (Some true)). Qed.
