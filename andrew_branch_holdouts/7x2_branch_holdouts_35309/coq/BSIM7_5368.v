(* BSIM7_5368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140658859 ops=87855179 p=10 *)
Lemma bsim_5368_00 : halts (TM_from_str "1RB1LA_0RC0RD_0RD0RF_1LE1LF_1LA---_1LG1RF_1LD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855195). vm_cast_no_check (eq_refl (Some true)). Qed.
