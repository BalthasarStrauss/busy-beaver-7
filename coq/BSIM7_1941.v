(* BSIM7_1941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52093246675347 ops=28051291 p=12 *)
Lemma bsim_1941_00 : halts (TM_from_str "1RB0RC_0RC1LE_1LD0LE_0LB1RF_1RD0LE_0RG---_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28051307). vm_cast_no_check (eq_refl (Some true)). Qed.
