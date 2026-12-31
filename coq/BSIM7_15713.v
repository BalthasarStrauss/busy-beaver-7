(* BSIM7_15713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79164912701042 ops=27195432 p=10 *)
Lemma bsim_15713_00 : halts (TM_from_str "1RB---_1RC0LF_1RD0RB_1RE0RA_1LF0RG_1LB0LE_0LE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27195448). vm_cast_no_check (eq_refl (Some true)). Qed.
