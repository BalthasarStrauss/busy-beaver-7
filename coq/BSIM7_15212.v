(* BSIM7_15212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81397232865526 ops=21460402 p=12 *)
Lemma bsim_15212_00 : halts (TM_from_str "1RB1RG_1LC0LB_1RD0LB_0RB0RE_1RF---_0RA0RG_0LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21460418). vm_cast_no_check (eq_refl (Some true)). Qed.
