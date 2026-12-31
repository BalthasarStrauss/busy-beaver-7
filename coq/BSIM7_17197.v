(* BSIM7_17197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115290284816246 ops=24010497 p=12 *)
Lemma bsim_17197_00 : halts (TM_from_str "1RB0LE_1LB1RC_1RE1LD_1LA0LD_0RF0LF_1RB1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24010513). vm_cast_no_check (eq_refl (Some true)). Qed.
