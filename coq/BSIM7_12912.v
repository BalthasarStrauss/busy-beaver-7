(* BSIM7_12912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25636345005 ops=39918341 p=12 *)
Lemma bsim_12912_00 : halts (TM_from_str "1RB0RD_1LC0RG_0LE0RD_0LF0LC_1LD0RB_0RG1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39918357). vm_cast_no_check (eq_refl (Some true)). Qed.
