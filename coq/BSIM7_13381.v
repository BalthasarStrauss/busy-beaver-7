(* BSIM7_13381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773918547946 ops=30254025 p=12 *)
Lemma bsim_13381_00 : halts (TM_from_str "1RB0LC_1LC0RB_0RD1LD_1LE1RB_0LF0LG_1LA0RD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254041). vm_cast_no_check (eq_refl (Some true)). Qed.
