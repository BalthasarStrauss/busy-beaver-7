(* BSIM7_5566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46689130349 ops=24934462 p=12 *)
Lemma bsim_5566_00 : halts (TM_from_str "1RB0LC_1LC1LE_0RB0LD_1RA1RB_1LG0RF_1RE1RF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24934478). vm_cast_no_check (eq_refl (Some true)). Qed.
