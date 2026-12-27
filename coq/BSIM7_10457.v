(* BSIM7_10457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90804297453338 ops=44579652 p=12 *)
Lemma bsim_10457_00 : halts (TM_from_str "1RB1RC_1LA0RA_1RF1RD_1LE1RF_0LC0LE_0RB0RG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44579668). vm_cast_no_check (eq_refl (Some true)). Qed.
