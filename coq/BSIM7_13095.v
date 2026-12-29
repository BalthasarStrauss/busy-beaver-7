(* BSIM7_13095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33480434803579 ops=38246440 p=12 *)
Lemma bsim_13095_00 : halts (TM_from_str "1RB0RG_1RC1LB_1LD0RF_1RC0LE_1RB0LD_1RA1RF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38246456). vm_cast_no_check (eq_refl (Some true)). Qed.
