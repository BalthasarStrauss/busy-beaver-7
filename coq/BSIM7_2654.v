(* BSIM7_2654.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2654) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62854990242250 ops=34711196 p=10 *)
Lemma bsim_2654_00 : halts (TM_from_str "1RB---_0LC1LB_1LE1LD_0LE0LD_1RF1LA_0RG0RF_1LA1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34711212). vm_cast_no_check (eq_refl (Some true)). Qed.
