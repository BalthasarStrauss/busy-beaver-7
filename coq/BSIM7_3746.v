(* BSIM7_3746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082484899721 ops=30827359 p=12 *)
Lemma bsim_3746_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_0LF0RA_0LG0LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30827375). vm_cast_no_check (eq_refl (Some true)). Qed.
