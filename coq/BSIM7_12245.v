(* BSIM7_12245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54438808457079 ops=20639719 p=10 *)
Lemma bsim_12245_00 : halts (TM_from_str "1RB0LG_1LC1RF_0RE0LD_0RE1LE_1LB1LA_0RE0RB_---1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20639735). vm_cast_no_check (eq_refl (Some true)). Qed.
