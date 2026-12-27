(* BSIM7_7540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100879002407894 ops=24010497 p=12 *)
Lemma bsim_7540_00 : halts (TM_from_str "1RB0LE_1LB1RC_1RE1LD_1LA0LD_0RF0RD_1RB0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24010513). vm_cast_no_check (eq_refl (Some true)). Qed.
