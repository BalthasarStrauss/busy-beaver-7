(* BSIM7_10390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44370695444208 ops=44363942 p=12 *)
Lemma bsim_10390_00 : halts (TM_from_str "1RB1LD_1RC1LB_1LA0RF_1LA0LE_1LA---_1RG0RB_0RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44363958). vm_cast_no_check (eq_refl (Some true)). Qed.
