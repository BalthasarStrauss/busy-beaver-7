(* BSIM7_10215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14393434609438 ops=43790497 p=12 *)
Lemma bsim_10215_00 : halts (TM_from_str "1RB1RB_1LC0RF_---0LD_1RE1LG_1LB0RB_1LE1RF_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43790513). vm_cast_no_check (eq_refl (Some true)). Qed.
