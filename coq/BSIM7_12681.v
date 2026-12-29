(* BSIM7_12681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28038762227438 ops=28477774 p=12 *)
Lemma bsim_12681_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LA0RD_1RC1LE_1LF---_1LD1LG_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28477790). vm_cast_no_check (eq_refl (Some true)). Qed.
