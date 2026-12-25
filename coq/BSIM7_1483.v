(* BSIM7_1483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43979187276339 ops=24052344 p=11 *)
Lemma bsim_1483_00 : halts (TM_from_str "1RB0LG_1LC1RC_0LE1RD_1RC0RD_1LF0RB_1LA1LE_---0LB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 24052360). vm_cast_no_check (eq_refl (Some true)). Qed.
