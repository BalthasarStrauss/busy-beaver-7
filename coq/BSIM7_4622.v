(* BSIM7_4622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63826140091978 ops=34789061 p=12 *)
Lemma bsim_4622_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC---_1LF0LB_0RF0LG_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34789077). vm_cast_no_check (eq_refl (Some true)). Qed.
