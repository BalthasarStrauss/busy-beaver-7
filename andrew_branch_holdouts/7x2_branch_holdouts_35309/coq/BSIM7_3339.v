(* BSIM7_3339.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45345893672891 ops=29710833 p=12 *)
Lemma bsim_3339_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RC_0LG---_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29710849). vm_cast_no_check (eq_refl (Some true)). Qed.
