(* BSIM7_7981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35389269336940 ops=20439403 p=12 *)
Lemma bsim_7981_00 : halts (TM_from_str "1RB0LE_1RC1RG_1LC1RD_0RA1LE_1RF0LE_0RC---_0RF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20439419). vm_cast_no_check (eq_refl (Some true)). Qed.
