(* BSIM7_12041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190170819818748 ops=33835520 p=12 *)
Lemma bsim_12041_00 : halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RG0RC_1RA1RF_---0LD_1RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33835536). vm_cast_no_check (eq_refl (Some true)). Qed.
