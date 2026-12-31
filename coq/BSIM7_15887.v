(* BSIM7_15887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62770252210 ops=25115054 p=12 *)
Lemma bsim_15887_00 : halts (TM_from_str "1RB0RA_1LC1RC_1RA1RD_0RF1LE_0LE0LF_1LC1RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25115070). vm_cast_no_check (eq_refl (Some true)). Qed.
