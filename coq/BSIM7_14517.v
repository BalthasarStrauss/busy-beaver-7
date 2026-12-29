(* BSIM7_14517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245986991399 ops=23042101 p=12 *)
Lemma bsim_14517_00 : halts (TM_from_str "1RB1LG_1LC0RB_1RD0LD_1LE1LD_0LF1LA_0RA1LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
