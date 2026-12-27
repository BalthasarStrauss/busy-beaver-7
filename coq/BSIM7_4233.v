(* BSIM7_4233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773906028728 ops=30254025 p=12 *)
Lemma bsim_4233_00 : halts (TM_from_str "1RB0RA_1LC0RA_0RC1LD_1LE---_0LF0LD_1LG0RD_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254041). vm_cast_no_check (eq_refl (Some true)). Qed.
