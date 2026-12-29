(* BSIM7_15483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48829995223058 ops=23365829 p=12 *)
Lemma bsim_15483_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LB0LD_1RF0RA_1RB0LE_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23365845). vm_cast_no_check (eq_refl (Some true)). Qed.
