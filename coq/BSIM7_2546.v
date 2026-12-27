(* BSIM7_2546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17467464914263 ops=22382626 p=9 *)
Lemma bsim_2546_00 : halts (TM_from_str "1RB0RA_1LC0RG_0LA0LD_0LE0LD_0RF1LC_1LA---_1RA1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22382642). vm_cast_no_check (eq_refl (Some true)). Qed.
