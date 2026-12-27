(* BSIM7_10135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112983271415814 ops=31328498 p=12 *)
Lemma bsim_10135_00 : halts (TM_from_str "1RB0RG_1RC0LA_1LD0RA_1RA0LE_0LC1LF_1RE0LB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31328514). vm_cast_no_check (eq_refl (Some true)). Qed.
