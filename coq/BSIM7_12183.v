(* BSIM7_12183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92120988104668 ops=33605834 p=12 *)
Lemma bsim_12183_00 : halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1LC0LE_1LG0RF_1LG---_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605850). vm_cast_no_check (eq_refl (Some true)). Qed.
