(* BSIM7_1838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1086496203712 ops=6165074 p=12 *)
Lemma bsim_1838_00 : halts (TM_from_str "1RB---_1RC1LE_1LD0RD_1RF1LB_1LB0LE_1RC0RG_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6165090). vm_cast_no_check (eq_refl (Some true)). Qed.
