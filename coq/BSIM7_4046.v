(* BSIM7_4046.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4046) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33817809714265 ops=24135848 p=12 *)
Lemma bsim_4046_00 : halts (TM_from_str "1RB---_1RC1LC_1LD0RF_0LE0LB_1LB1LG_0RG1RF_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24135864). vm_cast_no_check (eq_refl (Some true)). Qed.
