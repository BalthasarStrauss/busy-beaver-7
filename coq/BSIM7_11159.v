(* BSIM7_11159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286510179545 ops=43740792 p=12 *)
Lemma bsim_11159_00 : halts (TM_from_str "1RB1LG_1LC0LE_1LA1LD_1LC0RB_1LC1RF_0RE0RF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
