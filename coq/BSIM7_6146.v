(* BSIM7_6146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42447403009074 ops=28424343 p=12 *)
Lemma bsim_6146_00 : halts (TM_from_str "1RB1RD_1LC0RB_0LD0LC_1RE0RG_1RF0RA_0RA0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28424359). vm_cast_no_check (eq_refl (Some true)). Qed.
