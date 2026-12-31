(* BSIM7_18511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27213053510163 ops=23426943 p=10 *)
Lemma bsim_18511_00 : halts (TM_from_str "1RB1LE_1RC1RB_0RD0RC_1LE1RF_1LA0LE_0RG1RA_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23426959). vm_cast_no_check (eq_refl (Some true)). Qed.
