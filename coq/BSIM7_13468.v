(* BSIM7_13468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87331017354 ops=42195296 p=8 *)
Lemma bsim_13468_00 : halts (TM_from_str "1RB0RF_1RC0LA_1LC0LD_1LE0LD_1RA0LB_1RA1RG_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42195312). vm_cast_no_check (eq_refl (Some true)). Qed.
