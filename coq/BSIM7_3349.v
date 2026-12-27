(* BSIM7_3349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=356242012768543 ops=38347800 p=12 *)
Lemma bsim_3349_00 : halts (TM_from_str "1RB0RG_1LC1RB_1RD0LB_0LF0LE_1RA1LD_1RE---_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38347816). vm_cast_no_check (eq_refl (Some true)). Qed.
