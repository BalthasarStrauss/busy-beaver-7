(* BSIM7_5434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148180944539 ops=87855389 p=10 *)
Lemma bsim_5434_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LD0RF_1LA1LE_---0LF_1LG1RF_0RD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855405). vm_cast_no_check (eq_refl (Some true)). Qed.
