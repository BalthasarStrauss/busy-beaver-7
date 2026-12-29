(* BSIM7_252.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528143628 ops=854460 p=12 *)
Lemma bsim_252_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1LG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=51528143620 ops=854460 p=12 *)
Lemma bsim_252_01 : ~ halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=51528143628 ops=854460 p=12 *)
Lemma bsim_252_02 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854476). vm_cast_no_check (eq_refl (Some true)). Qed.
