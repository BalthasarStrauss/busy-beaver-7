(* BSIM7_1084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56407447400 ops=20288341 p=10 *)
Lemma bsim_1084_00 : halts (TM_from_str "1RB1RG_1RC1LD_1RD0LG_1RE0LD_1LB0RF_1RB1RA_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20288357). vm_cast_no_check (eq_refl (Some true)). Qed.
