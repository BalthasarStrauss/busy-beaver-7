(* BSIM7_455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=539927765573 ops=6891978 p=12 *)
Lemma bsim_455_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA0RG_1LA1LE_0RA1RB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6891994). vm_cast_no_check (eq_refl (Some true)). Qed.
