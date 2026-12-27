(* BSIM7_6509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215814 ops=23042101 p=12 *)
Lemma bsim_6509_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LG1RD_---1RE_0LF1LA_0RA1LF_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
