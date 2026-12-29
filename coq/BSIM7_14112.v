(* BSIM7_14112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20758561625 ops=23793492 p=12 *)
Lemma bsim_14112_00 : halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_1RE1LD_1RC1RA_1LC1RF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23793508). vm_cast_no_check (eq_refl (Some true)). Qed.
