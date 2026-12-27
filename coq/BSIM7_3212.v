(* BSIM7_3212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67357536518 ops=25036708 p=8 *)
Lemma bsim_3212_00 : halts (TM_from_str "1RB1LB_1RC0LA_0RD0RB_1LD0LE_0LG0LF_1RB1LE_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25036724). vm_cast_no_check (eq_refl (Some true)). Qed.
