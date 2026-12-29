(* BSIM7_6656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14906970659 ops=175808496 p=10 *)
Lemma bsim_6656_00 : halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1RE0LF_0RA1RD_---1LC_0RC1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 175808512). vm_cast_no_check (eq_refl (Some true)). Qed.
