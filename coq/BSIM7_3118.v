(* BSIM7_3118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=728467683293 ops=37495913 p=12 *)
Lemma bsim_3118_00 : halts (TM_from_str "1RB1RC_1LC0LD_0RF0RD_1LC1LE_1LB0RB_---1RG_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37495929). vm_cast_no_check (eq_refl (Some true)). Qed.
