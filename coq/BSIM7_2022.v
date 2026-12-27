(* BSIM7_2022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=355722875597 ops=29072789 p=8 *)
Lemma bsim_2022_00 : halts (TM_from_str "1RB1RA_0LC0RC_1RB1LD_0RA0LE_1LF---_0LG0RD_1LC1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29072805). vm_cast_no_check (eq_refl (Some true)). Qed.
