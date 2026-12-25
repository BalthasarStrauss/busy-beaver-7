(* BSIM7_1118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34308117144 ops=20844667 p=6 *)
Lemma bsim_1118_00 : halts (TM_from_str "1RB0LD_1RC---_1RD0LF_1RE0LC_1LC0RD_1LG0RF_1LD1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20844683). vm_cast_no_check (eq_refl (Some true)). Qed.
