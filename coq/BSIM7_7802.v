(* BSIM7_7802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87013744225882 ops=30932892 p=9 *)
Lemma bsim_7802_00 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RF1RB_1LB0RF_---0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 30932908). vm_cast_no_check (eq_refl (Some true)). Qed.
