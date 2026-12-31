(* BSIM7_15772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60766564406690 ops=21125387 p=12 *)
Lemma bsim_15772_00 : halts (TM_from_str "1RB1RG_1RC0LB_1LD1RE_---1LB_0RG1RF_1LC0RA_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21125403). vm_cast_no_check (eq_refl (Some true)). Qed.
