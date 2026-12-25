(* BSIM7_1273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37608007694 ops=21043420 p=12 *)
Lemma bsim_1273_00 : halts (TM_from_str "1RB0RF_0RC0LE_1LC0LD_1RA1RC_0RD1LB_1RA0RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21043436). vm_cast_no_check (eq_refl (Some true)). Qed.
