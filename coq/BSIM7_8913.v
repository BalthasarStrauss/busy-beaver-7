(* BSIM7_8913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158122145611214 ops=41032893 p=10 *)
Lemma bsim_8913_00 : halts (TM_from_str "1RB1RD_1LC1LC_1LE0RA_1RC1RA_1LF0LB_1RD0LG_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41032909). vm_cast_no_check (eq_refl (Some true)). Qed.
