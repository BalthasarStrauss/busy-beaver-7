(* BSIM7_581.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108347232615 ops=51875466 p=12 *)
Lemma bsim_581_00 : halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1LE0RA_1RF1LD_0LE1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51875482). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=162578198075 ops=51898183 p=12 *)
Lemma bsim_581_01 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_0LE0LA_1LC1LF_0RG0RC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51898199). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108410986592 ops=51898183 p=12 *)
Lemma bsim_581_02 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_0LE0LG_1LC1LA_1RB0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51898199). vm_cast_no_check (eq_refl (Some true)). Qed.
