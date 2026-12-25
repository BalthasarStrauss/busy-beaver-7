(* BSIM7_471.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125529468365 ops=48007788 p=12 *)
Lemma bsim_471_00 : halts (TM_from_str "1RB0LD_0RC1RF_0LD0RG_1LE0RG_1LA1LD_---1RB_1LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48007804). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=801012394095154 ops=92032164 p=10 *)
Lemma bsim_471_01 : halts (TM_from_str "1RB1LD_0RC1RD_1RD0RF_1LA0LE_1LD0RA_0RD1RG_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 92032180). vm_cast_no_check (eq_refl (Some true)). Qed.
