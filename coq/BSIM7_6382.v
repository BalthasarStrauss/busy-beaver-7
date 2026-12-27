(* BSIM7_6382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11364645923601 ops=21467644 p=12 *)
Lemma bsim_6382_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RB_0RA1RF_0RD0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21467660). vm_cast_no_check (eq_refl (Some true)). Qed.
