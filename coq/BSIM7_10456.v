(* BSIM7_10456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90804302954858 ops=44579652 p=12 *)
Lemma bsim_10456_00 : halts (TM_from_str "1RB1RC_1LA0RA_1RF1RD_1LE0LA_0LC0LE_0RB1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44579668). vm_cast_no_check (eq_refl (Some true)). Qed.
