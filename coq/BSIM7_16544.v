(* BSIM7_16544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18727567403628 ops=22263541 p=12 *)
Lemma bsim_16544_00 : halts (TM_from_str "1RB1RD_1RC0RB_1LA0RA_0RG1LE_0LB0LF_0LD0LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22263557). vm_cast_no_check (eq_refl (Some true)). Qed.
