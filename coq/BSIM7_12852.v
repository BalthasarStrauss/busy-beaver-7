(* BSIM7_12852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98186316473047 ops=30293328 p=12 *)
Lemma bsim_12852_00 : halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA1RG_1LA0LE_1RB1LD_0RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293344). vm_cast_no_check (eq_refl (Some true)). Qed.
