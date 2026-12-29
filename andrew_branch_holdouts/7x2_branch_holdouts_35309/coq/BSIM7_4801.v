(* BSIM7_4801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11469763589 ops=13674080 p=10 *)
Lemma bsim_4801_00 : halts (TM_from_str "1RB0LB_1LC0LA_1LF0LD_1LE0LG_0LB0RF_1RE0RF_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 13674096). vm_cast_no_check (eq_refl (Some true)). Qed.
