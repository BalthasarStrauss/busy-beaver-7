(* BSIM7_325.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=114747168448 ops=1627064 p=12 *)
Lemma bsim_325_00 : ~ halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1LG_1RF0RA_1LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1627080). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=192506467360 ops=1911920 p=12 *)
Lemma bsim_325_01 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1911936). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=192506467360 ops=1911920 p=12 *)
Lemma bsim_325_02 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1911936). vm_cast_no_check (eq_refl (Some true)). Qed.
