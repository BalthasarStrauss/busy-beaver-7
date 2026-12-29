(* BSIM7_11516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7937584826616 ops=23696107 p=12 *)
Lemma bsim_11516_00 : halts (TM_from_str "1RB1RA_0LC0RG_1LE0RD_1RC1RE_1RA0LF_0LB0LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23696123). vm_cast_no_check (eq_refl (Some true)). Qed.
