(* BSIM7_11863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082507735373 ops=30827359 p=12 *)
Lemma bsim_11863_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA0RA_0LF0RA_0LG0LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827375). vm_cast_no_check (eq_refl (Some true)). Qed.
