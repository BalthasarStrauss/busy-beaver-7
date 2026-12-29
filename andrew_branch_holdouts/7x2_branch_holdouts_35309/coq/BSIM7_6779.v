(* BSIM7_6779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=681067328937180 ops=199299278 p=12 *)
Lemma bsim_6779_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1RE0RC_0RA0RF_0RB---_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 199299294). vm_cast_no_check (eq_refl (Some true)). Qed.
