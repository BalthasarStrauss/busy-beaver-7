(* BSIM7_1540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1870702781394 ops=2903628 p=12 *)
Lemma bsim_1540_00 : halts (TM_from_str "1RB---_0RC1RD_1LD1RC_1LE0RB_1RF0LE_1RB0RG_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2903644). vm_cast_no_check (eq_refl (Some true)). Qed.
