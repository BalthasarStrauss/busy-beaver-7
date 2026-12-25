(* BSIM7_1371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215809 ops=23042101 p=12 *)
Lemma bsim_1371_00 : halts (TM_from_str "1RB0LD_1LC0RG_0RA1LC_1LE---_1LF1LE_0LC1LA_1LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
