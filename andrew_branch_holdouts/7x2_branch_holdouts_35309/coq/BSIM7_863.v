(* BSIM7_863.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900273599 ops=1547596 p=12 *)
Lemma bsim_863_00 : halts (TM_from_str "1RB1LG_1RC1LB_1LB0LD_1LA1LE_1RF1LC_0RD0RF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273597 ops=1547596 p=12 *)
Lemma bsim_863_01 : halts (TM_from_str "1RB1LG_1RC1LB_1LB0LD_1LA1LE_1RF1LC_0RD0RF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273587 ops=1547596 p=12 *)
Lemma bsim_863_02 : halts (TM_from_str "1RB1LG_1RC1LB_1LB0LD_1LA1LE_1RF1LC_0RD0RF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
