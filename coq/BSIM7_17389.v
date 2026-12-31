(* BSIM7_17389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443596 ops=20760798 p=12 *)
Lemma bsim_17389_00 : halts (TM_from_str "1RB0LG_1LC0RB_1RE0RD_0LF1LA_1LD1LE_0RA1LF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.
