(* BSIM7_4960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99537036584610 ops=31693775 p=10 *)
Lemma bsim_4960_00 : halts (TM_from_str "1RB0RD_1RC0LG_1LD1RA_0RE0LD_0LC1RF_0RB---_1RF0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31693791). vm_cast_no_check (eq_refl (Some true)). Qed.
