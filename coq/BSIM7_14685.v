(* BSIM7_14685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19472234890463 ops=23062454 p=12 *)
Lemma bsim_14685_00 : halts (TM_from_str "1RB---_0RC1RF_1LD1RA_0LE0LD_1RA1LD_0RG1RB_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23062470). vm_cast_no_check (eq_refl (Some true)). Qed.
