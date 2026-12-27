(* BSIM7_3244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42063179459 ops=30184946 p=3 *)
Lemma bsim_3244_00 : halts (TM_from_str "1RB---_1LC0RG_1RF0RD_1LE0LD_0RE1LB_0RA1RG_1RB1RC") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184962). vm_cast_no_check (eq_refl (Some true)). Qed.
