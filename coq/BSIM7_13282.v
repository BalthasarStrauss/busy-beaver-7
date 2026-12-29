(* BSIM7_13282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39582475224094 ops=41382389 p=12 *)
Lemma bsim_13282_00 : halts (TM_from_str "1RB0RE_1RC0RD_1LB0RF_0LE0LD_1RF1LD_1RG---_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41382405). vm_cast_no_check (eq_refl (Some true)). Qed.
