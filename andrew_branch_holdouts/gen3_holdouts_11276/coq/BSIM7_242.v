(* BSIM7_242.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528143629 ops=854460 p=12 *)
Lemma bsim_242_00 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143628 ops=854460 p=12 *)
Lemma bsim_242_01 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE1LG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143629 ops=854460 p=12 *)
Lemma bsim_242_02 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RD0RF_0RE1LG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.
