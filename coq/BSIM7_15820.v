(* BSIM7_15820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41072714848277 ops=27466001 p=12 *)
Lemma bsim_15820_00 : halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RF_0RB0RG_1RD1RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27466017). vm_cast_no_check (eq_refl (Some true)). Qed.
