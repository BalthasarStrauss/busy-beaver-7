(* BSIM7_840.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65987535604491 ops=44685000 p=12 *)
Lemma bsim_840_00 : halts (TM_from_str "1RB---_1LC0RD_0RE1LA_1RE0RE_1LF1RB_1LC1LG_0LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44685016). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34164535706 ops=44700735 p=6 *)
Lemma bsim_840_01 : halts (TM_from_str "1RB0LC_1RC0LE_1LD0RG_---0LE_0RG0LF_1RE1LG_0LA0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34164705641 ops=44700735 p=6 *)
Lemma bsim_840_02 : halts (TM_from_str "1RB0LG_1RC0LD_1LB0RF_0RF0LE_0RC1LF_0LA0RB_---0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44700751). vm_cast_no_check (eq_refl (Some true)). Qed.
