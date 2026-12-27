(* BSIM7_7336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28944970212409 ops=20681370 p=12 *)
Lemma bsim_7336_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RD0LB_0RE1RD_0RF0LF_0RA1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20681386). vm_cast_no_check (eq_refl (Some true)). Qed.
