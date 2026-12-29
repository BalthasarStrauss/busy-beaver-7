(* BSIM7_266.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=21014169646 ops=856771 p=12 *)
Lemma bsim_266_00 : ~ halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_1RG0RE_1RG---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 856787). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=32316767251 ops=907439 p=12 *)
Lemma bsim_266_01 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0LG_1LE1LD_1RA0LD_1RA0RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907439 p=12 *)
Lemma bsim_266_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0LG_1LE1LD_1RA0LD_1RA0RE_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.
