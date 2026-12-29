(* BSIM7_11695.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11695) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13132945014483 ops=21918445 p=12 *)
Lemma bsim_11695_00 : halts (TM_from_str "1RB1RG_1RC0LA_1LD0LC_0LE1LB_1RF0RF_0RA1RC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21918461). vm_cast_no_check (eq_refl (Some true)). Qed.
