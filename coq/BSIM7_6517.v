(* BSIM7_6517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55873470976394 ops=24164491 p=12 *)
Lemma bsim_6517_00 : halts (TM_from_str "1RB1RF_1RC---_1LD1LE_0RA0LC_1LC1LD_0RE1RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24164507). vm_cast_no_check (eq_refl (Some true)). Qed.
