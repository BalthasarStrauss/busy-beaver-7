(* BSIM7_6842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70121317636 ops=25633862 p=12 *)
Lemma bsim_6842_00 : halts (TM_from_str "1RB0RE_0RC1RG_0LD1LE_1LD1RC_0RF1LE_---0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
