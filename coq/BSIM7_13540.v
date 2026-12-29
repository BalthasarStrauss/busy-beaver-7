(* BSIM7_13540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188925627 ops=26450485 p=12 *)
Lemma bsim_13540_00 : halts (TM_from_str "1RB1RE_0LC0RE_0LD1LC_0RA1LG_1RF---_1RB1RG_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.
