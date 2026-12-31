(* BSIM7_15991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=609112562149 ops=23357839 p=8 *)
Lemma bsim_15991_00 : halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1RC0LE_1LD1LE_1RG0RF_0RA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23357855). vm_cast_no_check (eq_refl (Some true)). Qed.
