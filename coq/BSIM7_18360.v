(* BSIM7_18360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104458589515860 ops=22893497 p=12 *)
Lemma bsim_18360_00 : halts (TM_from_str "1RB---_1RC0LD_1RD0RG_1LE1RA_1RF0LE_1LB0RG_0RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22893513). vm_cast_no_check (eq_refl (Some true)). Qed.
