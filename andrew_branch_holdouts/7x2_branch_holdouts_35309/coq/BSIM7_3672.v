(* BSIM7_3672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37370913102 ops=32413174 p=12 *)
Lemma bsim_3672_00 : halts (TM_from_str "1RB---_1RC1RF_1LD1RC_1LD0LE_1RB1LE_1RG0RC_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413190). vm_cast_no_check (eq_refl (Some true)). Qed.
