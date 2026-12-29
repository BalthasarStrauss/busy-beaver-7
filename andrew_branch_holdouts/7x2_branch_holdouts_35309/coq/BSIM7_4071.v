(* BSIM7_4071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22633024222882 ops=42857379 p=12 *)
Lemma bsim_4071_00 : halts (TM_from_str "1RB1LB_1RC0RF_1LD0LC_1RE0LC_0RB0LB_1RD0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42857395). vm_cast_no_check (eq_refl (Some true)). Qed.
