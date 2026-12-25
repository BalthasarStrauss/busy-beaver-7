(* BSIM7_628.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11870100704984 ops=20058146 p=12 *)
Lemma bsim_628_00 : halts (TM_from_str "1RB0RA_1LC1RF_1LA0LD_0LE0LG_1LC---_0LF1RA_1LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20058162). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=119429006107 ops=20084548 p=12 *)
Lemma bsim_628_01 : halts (TM_from_str "1RB---_1LC0RD_1LD0LC_1LE0RG_0LF1LA_0RA1RB_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20084564). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=79236577322116 ops=20088353 p=10 *)
Lemma bsim_628_02 : halts (TM_from_str "1RB1LC_0LA1RG_1RD1LE_0RA0RB_1RF0LE_0LC0RC_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20088369). vm_cast_no_check (eq_refl (Some true)). Qed.
