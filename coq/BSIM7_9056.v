(* BSIM7_9056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14372310692881 ops=41422959 p=12 *)
Lemma bsim_9056_00 : halts (TM_from_str "1RB1RF_1LC0LD_1RD0LB_0RD1LE_1LC0RA_1RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41422975). vm_cast_no_check (eq_refl (Some true)). Qed.
