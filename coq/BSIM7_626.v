(* BSIM7_626.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=371340788636 ops=71331808 p=12 *)
Lemma bsim_626_00 : halts (TM_from_str "1RB1LC_0LA0RD_1LA0LE_0RF1RA_0RB1RG_---0RG_0RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71331824). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185728944401 ops=71348419 p=12 *)
Lemma bsim_626_01 : halts (TM_from_str "1RB1LD_0RC0RE_1LD1RG_1LA0LC_0RF1RA_---0RG_0RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71348435). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185728944407 ops=71348419 p=12 *)
Lemma bsim_626_02 : halts (TM_from_str "1RB1LE_0LC0RF_1LE1RD_0RC1LE_1LA0LC_0RG1RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71348435). vm_cast_no_check (eq_refl (Some true)). Qed.
