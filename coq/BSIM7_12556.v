(* BSIM7_12556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246146714320082 ops=36864678 p=12 *)
Lemma bsim_12556_00 : halts (TM_from_str "1RB1LG_1RC0LB_1LD0RC_0LA1LE_1LC0LF_1RA0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36864694). vm_cast_no_check (eq_refl (Some true)). Qed.
