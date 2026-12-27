(* BSIM7_7163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24850161037305 ops=29635877 p=9 *)
Lemma bsim_7163_00 : halts (TM_from_str "1RB1LA_0LC0RC_1RE0LD_1LC0LA_1LA0RF_1RG---_1RC0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29635893). vm_cast_no_check (eq_refl (Some true)). Qed.
