(* BSIM7_18507.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18507) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142216078387994 ops=23042101 p=12 *)
Lemma bsim_18507_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RD1LA_1LE1LF_1LC1LE_---0LG_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
