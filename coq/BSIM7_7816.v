(* BSIM7_7816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81241828494054 ops=31525096 p=12 *)
Lemma bsim_7816_00 : halts (TM_from_str "1RB0RA_1LC0RG_1RA1LD_0LE1LF_0LC1LC_1LE0RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31525112). vm_cast_no_check (eq_refl (Some true)). Qed.
