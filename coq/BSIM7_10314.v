(* BSIM7_10314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131411821822 ops=44008951 p=12 *)
Lemma bsim_10314_00 : halts (TM_from_str "1RB0RC_1RC1RG_1LD1RE_0LF1RC_0LA0LD_1RA1LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44008967). vm_cast_no_check (eq_refl (Some true)). Qed.
