(* BSIM7_8069.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8069) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65637476731 ops=31304675 p=12 *)
Lemma bsim_8069_00 : halts (TM_from_str "1RB1RC_1LC1RF_0RA1LD_1LC0LE_1LA1RC_1RG0LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
