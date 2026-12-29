(* BSIM7_245.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528143628 ops=854460 p=12 *)
Lemma bsim_245_00 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE1RG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143632 ops=854460 p=12 *)
Lemma bsim_245_01 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE1RG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143629 ops=854460 p=12 *)
Lemma bsim_245_02 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE0LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.
