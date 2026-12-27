(* BSIM7_9783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91684715359 ops=42865621 p=12 *)
Lemma bsim_9783_00 : halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_0RB1LC_1LB1LF_1RA0RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42865637). vm_cast_no_check (eq_refl (Some true)). Qed.
