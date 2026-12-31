(* BSIM7_17181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164671347279537 ops=23954524 p=12 *)
Lemma bsim_17181_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RF_1RF0LE_1LG---_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23954540). vm_cast_no_check (eq_refl (Some true)). Qed.
