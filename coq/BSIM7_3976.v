(* BSIM7_3976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082507735279 ops=30827357 p=12 *)
Lemma bsim_3976_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA0RA_1LF0RA_1RB0LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827373). vm_cast_no_check (eq_refl (Some true)). Qed.
