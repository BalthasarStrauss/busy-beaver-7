(* BSIM7_10766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26930853507 ops=45167063 p=12 *)
Lemma bsim_10766_00 : halts (TM_from_str "1RB0LE_0LC1RB_1LE1LD_1LB0LA_1RF0RG_0RE1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45167079). vm_cast_no_check (eq_refl (Some true)). Qed.
