(* BSIM7_2296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46991621223 ops=32012580 p=4 *)
Lemma bsim_2296_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LD1RD_0RF0LE_1LC1LD_1RA0LF_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32012596). vm_cast_no_check (eq_refl (Some true)). Qed.
