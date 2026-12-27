(* BSIM7_9647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12151506774473 ops=27927536 p=12 *)
Lemma bsim_9647_00 : halts (TM_from_str "1RB1LC_1LC0RG_1RD0LC_0RE0RF_0LE1LC_1RA1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27927552). vm_cast_no_check (eq_refl (Some true)). Qed.
