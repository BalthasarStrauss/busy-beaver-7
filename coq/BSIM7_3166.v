(* BSIM7_3166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20343003437486 ops=20195965 p=10 *)
Lemma bsim_3166_00 : halts (TM_from_str "1RB1LC_0RC0RB_1LD1LA_1LE0LC_0LG0LF_0LC---_1RF0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20195981). vm_cast_no_check (eq_refl (Some true)). Qed.
