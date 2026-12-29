(* BSIM7_259.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21014169629 ops=856769 p=12 *)
Lemma bsim_259_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_1RG0RE_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=21014169642 ops=856770 p=12 *)
Lemma bsim_259_01 : ~ halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_0RG0RE_1LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 856786). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=21014169682 ops=856770 p=12 *)
Lemma bsim_259_02 : ~ halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_1LG0RE_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 856786). vm_cast_no_check (eq_refl (Some false)). Qed.
