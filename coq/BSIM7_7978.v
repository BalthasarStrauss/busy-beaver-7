(* BSIM7_7978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443598 ops=20306528 p=12 *)
Lemma bsim_7978_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RG0LD_1LE1LD_0LF1LA_0RA1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
