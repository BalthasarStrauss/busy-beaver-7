(* BSIM7_253.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528143632 ops=854460 p=12 *)
Lemma bsim_253_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143642 ops=854460 p=12 *)
Lemma bsim_253_01 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143629 ops=854460 p=12 *)
Lemma bsim_253_02 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.
