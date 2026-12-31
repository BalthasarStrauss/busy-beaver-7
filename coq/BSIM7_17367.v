(* BSIM7_17367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9437512134159 ops=24332449 p=12 *)
Lemma bsim_17367_00 : halts (TM_from_str "1RB1RG_0LC1LE_1RD0LC_0LB0RF_1RD1LC_1RA1LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24332465). vm_cast_no_check (eq_refl (Some true)). Qed.
