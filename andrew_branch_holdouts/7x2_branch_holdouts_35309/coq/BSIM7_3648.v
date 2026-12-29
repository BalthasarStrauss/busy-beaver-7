(* BSIM7_3648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37370920366 ops=32412975 p=12 *)
Lemma bsim_3648_00 : halts (TM_from_str "1RB1RE_1LC1RB_0RF0LD_1RA1LD_1RG0RB_---1LB_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32412991). vm_cast_no_check (eq_refl (Some true)). Qed.
