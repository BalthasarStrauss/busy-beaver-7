(* BSIM7_11481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572166019848 ops=47496736 p=12 *)
Lemma bsim_11481_00 : halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1RG0LE_0RD1LF_0LE0LF_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496752). vm_cast_no_check (eq_refl (Some true)). Qed.
