(* BSIM7_8574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120008853517668 ops=27236431 p=8 *)
Lemma bsim_8574_00 : halts (TM_from_str "1RB1LF_0LC0LA_0RE0RD_1RC1LB_1LF0LA_0LG---_1LD0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27236447). vm_cast_no_check (eq_refl (Some true)). Qed.
