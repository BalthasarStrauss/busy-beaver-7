(* BSIM7_14680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55853659424140 ops=22174924 p=12 *)
Lemma bsim_14680_00 : halts (TM_from_str "1RB0RD_1RC0LB_1RD0RG_1RE0LE_1LF0RA_1LD0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22174940). vm_cast_no_check (eq_refl (Some true)). Qed.
