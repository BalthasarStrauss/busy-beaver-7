(* BSIM7_7506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19032905573 ops=359681867 p=12 *)
Lemma bsim_7506_00 : halts (TM_from_str "1RB0RD_0RC0LB_0LD1RE_1LB0LG_0RA1RF_1RD---_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 359681883). vm_cast_no_check (eq_refl (Some true)). Qed.
