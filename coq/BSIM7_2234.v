(* BSIM7_2234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66105014280568 ops=31427297 p=10 *)
Lemma bsim_2234_00 : halts (TM_from_str "1RB1LB_0LC0LE_1LD1LC_1LA0LG_0LC1RF_0RE0RF_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31427313). vm_cast_no_check (eq_refl (Some true)). Qed.
