(* BSIM7_7649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30468812957550 ops=26873446 p=12 *)
Lemma bsim_7649_00 : halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_0RE1RB_1RF0LA_0RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26873462). vm_cast_no_check (eq_refl (Some true)). Qed.
