(* BSIM7_7054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1426664419697 ops=263099711 p=6 *)
Lemma bsim_7054_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0RG_1LE1RC_0RF0LE_0LD1RB_1RC0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 263099727). vm_cast_no_check (eq_refl (Some true)). Qed.
