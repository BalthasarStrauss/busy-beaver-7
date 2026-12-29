(* BSIM7_262.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=21014169658 ops=856771 p=12 *)
Lemma bsim_262_00 : ~ halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_0RG0RE_0RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 856787). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=21014169646 ops=856771 p=12 *)
Lemma bsim_262_01 : ~ halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_0RG0RE_0RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 856787). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=21014169646 ops=856771 p=12 *)
Lemma bsim_262_02 : ~ halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_0RG0RE_0RG---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 856787). vm_cast_no_check (eq_refl (Some false)). Qed.
