(* BSIM7_7908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5330458597636 ops=33744421 p=12 *)
Lemma bsim_7908_00 : halts (TM_from_str "1RB0LE_1RC0RA_0RD1RG_0LE1LE_1LA0LF_1LD0LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33744437). vm_cast_no_check (eq_refl (Some true)). Qed.
