(* BSIM7_5154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397743055384 ops=29158391 p=12 *)
Lemma bsim_5154_00 : halts (TM_from_str "1RB0RF_0LC---_0LE0LD_1LC1LD_1RF0LD_1RA0RG_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158407). vm_cast_no_check (eq_refl (Some true)). Qed.
