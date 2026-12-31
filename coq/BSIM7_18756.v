(* BSIM7_18756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23648606389355 ops=24775093 p=12 *)
Lemma bsim_18756_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_1LE---_1LF0RA_1RB0RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775109). vm_cast_no_check (eq_refl (Some true)). Qed.
