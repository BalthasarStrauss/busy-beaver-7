(* BSIM7_7069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93683226125413 ops=37847913 p=12 *)
Lemma bsim_7069_00 : halts (TM_from_str "1RB0LA_0LC0LB_1LF1RD_1RE1RG_0RC1RD_1LA---_0RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37847929). vm_cast_no_check (eq_refl (Some true)). Qed.
