(* BSIM7_6076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181608758781109 ops=20147005 p=12 *)
Lemma bsim_6076_00 : halts (TM_from_str "1RB1LD_1RC1RF_1LD1RE_0RE0LE_0LG1LA_0RB0RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20147021). vm_cast_no_check (eq_refl (Some true)). Qed.
