(* BSIM7_5816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98226184191124 ops=31558410 p=12 *)
Lemma bsim_5816_00 : halts (TM_from_str "1RB1LC_1LA1RF_0LD0LA_1LE1RB_0LB1LE_1RG0RD_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31558426). vm_cast_no_check (eq_refl (Some true)). Qed.
