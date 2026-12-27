(* BSIM7_4786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5983072556909 ops=24648516 p=8 *)
Lemma bsim_4786_00 : halts (TM_from_str "1RB1LG_1LC1LE_---0LD_1LA1RB_0LB1RF_0RE1RF_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24648532). vm_cast_no_check (eq_refl (Some true)). Qed.
