(* BSIM7_15407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17950380711627 ops=23317214 p=12 *)
Lemma bsim_15407_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD0LC_0RE1LC_1RF0LA_1RE1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23317230). vm_cast_no_check (eq_refl (Some true)). Qed.
