(* BSIM7_6699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12571648291606 ops=25590507 p=4 *)
Lemma bsim_6699_00 : halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC0LF_0RB0RF_0LG1LA_0RA1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25590523). vm_cast_no_check (eq_refl (Some true)). Qed.
