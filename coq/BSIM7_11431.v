(* BSIM7_11431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=299351666700 ops=47338906 p=9 *)
Lemma bsim_11431_00 : halts (TM_from_str "1RB---_1RC1RE_1RD0RA_1RE0RF_1LF1LD_1RG0LE_1RB1RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 47338922). vm_cast_no_check (eq_refl (Some true)). Qed.
