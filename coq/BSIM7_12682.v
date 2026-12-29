(* BSIM7_12682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46405715217241 ops=28612239 p=8 *)
Lemma bsim_12682_00 : halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_1LE1LG_1LB---_0RB1LC_0LF1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28612255). vm_cast_no_check (eq_refl (Some true)). Qed.
