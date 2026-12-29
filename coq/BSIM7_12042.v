(* BSIM7_12042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25433524194803 ops=33882446 p=12 *)
Lemma bsim_12042_00 : halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1LA1LE_0LG1LF_1LE0LF_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33882462). vm_cast_no_check (eq_refl (Some true)). Qed.
