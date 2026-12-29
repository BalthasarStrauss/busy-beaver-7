(* BSIM7_13126.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31052187195554 ops=22296243 p=12 *)
Lemma bsim_13126_00 : halts (TM_from_str "1RB0LE_1RC0RA_0RD1RC_1RE1RF_1LA0LE_0RB1RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22296259). vm_cast_no_check (eq_refl (Some true)). Qed.
