(* BSIM7_5370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140684643 ops=87855179 p=10 *)
Lemma bsim_5370_00 : halts (TM_from_str "1RB1LA_0RC0RD_0RD0RF_1LE1LF_1RA---_1LG1RF_0LD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855195). vm_cast_no_check (eq_refl (Some true)). Qed.
