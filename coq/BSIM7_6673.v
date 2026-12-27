(* BSIM7_6673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7330526082944 ops=22401861 p=12 *)
Lemma bsim_6673_00 : halts (TM_from_str "1RB0RD_1LC0RG_1RA0LD_1RC0LE_0LB0LF_1LD0LC_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22401877). vm_cast_no_check (eq_refl (Some true)). Qed.
