(* BSIM7_11828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68876375493957 ops=27877534 p=12 *)
Lemma bsim_11828_00 : halts (TM_from_str "1RB0RC_1RC1RG_1LD1RF_1RC0LE_0RC0LD_0RA1LE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27877550). vm_cast_no_check (eq_refl (Some true)). Qed.
