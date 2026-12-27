(* BSIM7_11385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50860961504 ops=47180826 p=4 *)
Lemma bsim_11385_00 : halts (TM_from_str "1RB0LF_1LC0RG_---0LD_1LE0LA_0RA1RC_1LA0RF_1RA1RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 47180842). vm_cast_no_check (eq_refl (Some true)). Qed.
