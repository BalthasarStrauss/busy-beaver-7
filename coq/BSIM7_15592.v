(* BSIM7_15592.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12130218255549 ops=26473056 p=12 *)
Lemma bsim_15592_00 : halts (TM_from_str "1RB0LB_1RC0RF_1LD1LG_1RB0LE_0LC1LD_0RA---_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26473072). vm_cast_no_check (eq_refl (Some true)). Qed.
