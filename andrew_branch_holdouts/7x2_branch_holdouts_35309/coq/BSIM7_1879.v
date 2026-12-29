(* BSIM7_1879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1182709126723 ops=7067585 p=12 *)
Lemma bsim_1879_00 : halts (TM_from_str "1RB---_1RC1LE_1RD0RG_1LB0RB_1RD1LF_1LE0LF_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7067601). vm_cast_no_check (eq_refl (Some true)). Qed.
