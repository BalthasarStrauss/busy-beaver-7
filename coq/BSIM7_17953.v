(* BSIM7_17953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443597 ops=23042101 p=12 *)
Lemma bsim_17953_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RG1LD_1LE1LD_0LF1LA_0RA1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
