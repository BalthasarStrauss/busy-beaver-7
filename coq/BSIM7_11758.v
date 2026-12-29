(* BSIM7_11758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95162687202790 ops=28753958 p=12 *)
Lemma bsim_11758_00 : halts (TM_from_str "1RB0RF_1LC0RG_1LD1LB_0LE0RA_1RF---_1RD0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28753974). vm_cast_no_check (eq_refl (Some true)). Qed.
