(* BSIM7_1364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62981898770139 ops=22924685 p=7 *)
Lemma bsim_1364_00 : halts (TM_from_str "1RB1RG_0RC0LE_1RD1LF_1LB1RA_0LD0LE_1RF0RB_0RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22924701). vm_cast_no_check (eq_refl (Some true)). Qed.
