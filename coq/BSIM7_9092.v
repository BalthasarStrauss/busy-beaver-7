(* BSIM7_9092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37002014269577 ops=23063053 p=8 *)
Lemma bsim_9092_00 : halts (TM_from_str "1RB0LE_0RC---_1RD0RG_0LE1RC_1LG1RF_1RE0RA_1RC0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23063069). vm_cast_no_check (eq_refl (Some true)). Qed.
