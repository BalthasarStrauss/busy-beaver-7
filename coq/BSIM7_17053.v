(* BSIM7_17053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56407447400 ops=20288341 p=10 *)
Lemma bsim_17053_00 : halts (TM_from_str "1RB1RF_1RC1LD_1RD0LG_1RE0LD_1LB0RA_1RB1RG_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20288357). vm_cast_no_check (eq_refl (Some true)). Qed.
