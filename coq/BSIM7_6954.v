(* BSIM7_6954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51121641074378 ops=23229799 p=12 *)
Lemma bsim_6954_00 : halts (TM_from_str "1RB1LG_0RC---_1LD0RA_0RE0LE_0LA1RF_1LD0RF_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23229815). vm_cast_no_check (eq_refl (Some true)). Qed.
