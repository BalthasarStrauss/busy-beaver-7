(* BSIM7_9390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179256231220 ops=42192307 p=12 *)
Lemma bsim_9390_00 : halts (TM_from_str "1RB0RC_1LC1RC_0RA0LD_1LE1RF_1LA0LE_0RD0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42192323). vm_cast_no_check (eq_refl (Some true)). Qed.
