(* BSIM7_4722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115485809958731 ops=33463641 p=12 *)
Lemma bsim_4722_00 : halts (TM_from_str "1RB1LE_1RC0LE_0LD1LC_1RE1LA_1RF1LG_---0RG_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33463657). vm_cast_no_check (eq_refl (Some true)). Qed.
