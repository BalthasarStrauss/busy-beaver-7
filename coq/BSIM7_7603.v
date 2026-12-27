(* BSIM7_7603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219623939844 ops=25577883 p=8 *)
Lemma bsim_7603_00 : halts (TM_from_str "1RB0RD_1LC0RD_0LD0LB_1RE0LB_1RF0RA_1RA0RG_0LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25577899). vm_cast_no_check (eq_refl (Some true)). Qed.
