(* BSIM7_11855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69413443929755 ops=30582494 p=7 *)
Lemma bsim_11855_00 : halts (TM_from_str "1RB1RF_0RC0LA_1LD1RG_0LD1LE_1RB0LE_1RA1RC_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30582510). vm_cast_no_check (eq_refl (Some true)). Qed.
