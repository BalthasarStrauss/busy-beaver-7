(* BSIM7_3798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140859664805 ops=23040505 p=10 *)
Lemma bsim_3798_00 : halts (TM_from_str "1RB0LE_1RC1RG_1RD1RA_1RE0RD_0LA0RF_1LE1RC_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23040521). vm_cast_no_check (eq_refl (Some true)). Qed.
