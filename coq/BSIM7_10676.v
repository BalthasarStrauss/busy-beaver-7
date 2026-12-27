(* BSIM7_10676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38202361203699 ops=39305870 p=12 *)
Lemma bsim_10676_00 : halts (TM_from_str "1RB0LC_1LA0LE_0LD---_1LB1RG_1LD0RF_1RE0LG_1LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39305886). vm_cast_no_check (eq_refl (Some true)). Qed.
