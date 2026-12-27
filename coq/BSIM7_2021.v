(* BSIM7_2021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=355720907513 ops=29072789 p=8 *)
Lemma bsim_2021_00 : halts (TM_from_str "1RB1LC_0LA0RD_0RD0LE_1RB1RD_1LF---_0LG0RC_1LA1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29072805). vm_cast_no_check (eq_refl (Some true)). Qed.
