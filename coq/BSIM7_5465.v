(* BSIM7_5465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77328331652 ops=34628540 p=11 *)
Lemma bsim_5465_00 : halts (TM_from_str "1RB---_1RC0RC_1LD0LE_1LE0LD_0RB1RF_1RB1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34628556). vm_cast_no_check (eq_refl (Some true)). Qed.
